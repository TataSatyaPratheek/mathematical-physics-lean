import Lake
open Lake DSL

package MathPhysics where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

@[default_target]
lean_lib MathPhysics where

lean_exe mathphysics where
  root := `Main
