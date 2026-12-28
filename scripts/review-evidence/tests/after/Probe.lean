/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module
public section
theorem source (x : Nat) : x = x := rfl
theorem Other.source : True := True.intro
private theorem hidden : True := True.intro
theorem changed (x : Nat) (_h : x > 0) : x = x := rfl
theorem renamed (y : Nat) : y = y := rfl
-- Other.source is only cited here.
theorem consumer (x : Nat) : x = x := source x
theorem unused : True := True.intro
