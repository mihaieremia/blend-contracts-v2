use std::{env, fs, path::PathBuf};

use quote::quote;
use syn::{ImplItem, Item, ItemConst, ItemImpl, ItemStruct, Type};

fn parse_source(path: &str) -> Vec<Item> {
    println!("cargo:rerun-if-changed={path}");
    let source = fs::read_to_string(path).expect("read Blend source");
    syn::parse_file(&source).expect("parse Blend source").items
}

fn find_struct(items: &[Item], name: &str) -> ItemStruct {
    let mut structure = items
        .iter()
        .find_map(|item| match item {
            Item::Struct(structure) if structure.ident == name => Some(structure.clone()),
            _ => None,
        })
        .unwrap_or_else(|| panic!("missing struct {name}"));
    // The audit crate uses the data fields without generating Soroban ABI serializers.
    structure
        .attrs
        .retain(|attr| !attr.path().is_ident("contracttype") && !attr.path().is_ident("derive"));
    structure
}

fn find_constant(items: Vec<Item>, name: &str) -> ItemConst {
    items
        .into_iter()
        .find_map(|item| match item {
            Item::Const(constant) if constant.ident == name => Some(constant),
            _ => None,
        })
        .unwrap_or_else(|| panic!("missing constant {name}"))
}

fn reserve_impl(items: Vec<Item>) -> ItemImpl {
    items
        .into_iter()
        .find_map(|item| match item {
            Item::Impl(implementation) if implementation.trait_.is_none() => {
                match implementation.self_ty.as_ref() {
                    Type::Path(path) if path.path.is_ident("Reserve") => Some(implementation),
                    _ => None,
                }
            }
            _ => None,
        })
        .expect("missing Reserve implementation")
}

fn main() {
    let reserve_items = parse_source("../../../../pool/src/pool/reserve.rs");
    let storage_items = parse_source("../../../../pool/src/storage.rs");
    let scalar = find_constant(
        parse_source("../../../../pool/src/constants.rs"),
        "SCALAR_12",
    );
    let reserve = find_struct(&reserve_items, "Reserve");
    let config = find_struct(&storage_items, "ReserveConfig");
    let data = find_struct(&storage_items, "ReserveData");
    let mut implementation = reserve_impl(reserve_items);
    let methods = [
        "to_asset_from_b_token",
        "to_asset_from_d_token",
        "to_b_token_up",
        "to_b_token_down",
        "to_d_token_up",
        "to_d_token_down",
    ];
    implementation.items.retain(|item| {
        matches!(item, ImplItem::Fn(method) if methods.iter().any(|name| method.sig.ident == *name))
    });
    assert_eq!(
        implementation.items.len(),
        methods.len(),
        "missing Reserve conversion"
    );

    let out = PathBuf::from(env::var_os("OUT_DIR").expect("Cargo OUT_DIR"));
    let selected = quote!(#scalar #reserve #config #data #implementation);
    fs::write(out.join("reserve_conversions.rs"), selected.to_string())
        .expect("write selected Blend source");
}
