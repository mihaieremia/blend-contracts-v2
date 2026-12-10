use std::{env, fs, path::PathBuf};

use quote::quote;
use syn::{
    parse_quote,
    visit_mut::{self, VisitMut},
    ExprCall, ExprForLoop, ExprMethodCall, ImplItem, Item, ItemFn, Type,
};

fn parse_source(path: &str) -> Vec<Item> {
    println!("cargo:rerun-if-changed={path}");
    let source = fs::read_to_string(path).expect("read Blend source");
    syn::parse_file(&source).expect("parse Blend source").items
}

struct LiftJournal;

impl VisitMut for LiftJournal {
    fn visit_expr_call_mut(&mut self, call: &mut ExprCall) {
        visit_mut::visit_expr_call_mut(self, call);
        if let syn::Expr::Path(function) = call.func.as_ref() {
            if let Some(name) = function.path.segments.last() {
                if [
                    "execute_submit",
                    "handle_transfers",
                    "handle_transfer_with_allowance",
                ]
                .iter()
                .any(|expected| name.ident == *expected)
                {
                    call.args.insert(0, parse_quote!(journal));
                }
            }
            if function.path == parse_quote!(Map::new) {
                assert_eq!(call.args.len(), 1);
                assert_eq!(call.args.first(), Some(&parse_quote!(e)));
                call.args = parse_quote!(&e.sdk);
            }
        }
    }

    fn visit_expr_method_call_mut(&mut self, call: &mut ExprMethodCall) {
        visit_mut::visit_expr_method_call_mut(self, call);
        if call.method == "transfer" || call.method == "transfer_from" {
            call.args.insert(0, parse_quote!(journal));
        }
    }

    fn visit_expr_for_loop_mut(&mut self, loop_: &mut ExprForLoop) {
        visit_mut::visit_expr_for_loop_mut(self, loop_);
        // The shared audit shim models Map::iter rather than the consuming iterator.
        if *loop_.expr == parse_quote!(net_balances) {
            loop_.expr = Box::new(parse_quote!(net_balances.iter()));
        }
    }
}

fn lift(mut function: ItemFn) -> ItemFn {
    function
        .sig
        .inputs
        .insert(0, parse_quote!(journal: &mut Vec<TokenCall>));
    LiftJournal.visit_item_fn_mut(&mut function);
    function
}

fn main() {
    let source = parse_source("../../../../pool/src/pool/submit.rs");
    let helper_names = [
        "execute_submit",
        "handle_transfers",
        "handle_transfer_with_allowance",
    ];
    let helpers: Vec<_> = source
        .into_iter()
        .filter_map(|item| match item {
            Item::Fn(function) if helper_names.iter().any(|name| function.sig.ident == *name) => {
                Some(lift(function))
            }
            _ => None,
        })
        .collect();
    assert_eq!(helpers.len(), helper_names.len(), "missing submit helper");

    let contracts = parse_source("../../../../pool/src/contract.rs");
    let endpoint_names = ["submit", "submit_with_allowance"];
    let endpoints = contracts.into_iter().find_map(|item| match item {
        Item::Impl(implementation) if matches!(implementation.self_ty.as_ref(),
            Type::Path(path) if path.path.is_ident("PoolContract"))
            && matches!(&implementation.trait_, Some((_, path, _)) if path.is_ident("Pool")) => {
                let methods: Vec<_> = implementation.items.into_iter()
                    .filter_map(|item| match item {
                        ImplItem::Fn(method) if endpoint_names.iter().any(|name| method.sig.ident == *name) => {
                            Some(lift(ItemFn {
                                attrs: method.attrs,
                                vis: parse_quote!(pub),
                                sig: method.sig,
                                block: Box::new(method.block),
                            }))
                        }
                        _ => None,
                    }).collect();
                Some(methods)
            }
        _ => None,
    }).expect("missing PoolContract implementation");
    assert_eq!(
        endpoints.len(),
        endpoint_names.len(),
        "missing submit endpoint"
    );

    let out = PathBuf::from(env::var_os("OUT_DIR").expect("Cargo OUT_DIR"));
    let selected = helpers
        .iter()
        .chain(&endpoints)
        .map(|function| quote!(#function).to_string())
        .collect::<Vec<_>>()
        .join("\n\n");
    fs::write(out.join("submit_projection.rs"), selected).expect("write selected Blend source");
}
