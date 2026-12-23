import Lake
open Lake DSL

package «OneSidedDieCert» where

@[default_target]
lean_lib «OneSidedDieCert» where
  roots := #[`OneSidedDieCert]

lean_lib «Audit» where
  roots := #[`Audit]
