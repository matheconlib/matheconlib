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
theorem changed (x : Nat) : x = x := rfl
theorem renamed (x : Nat) : x = x := rfl
theorem consumer (x : Nat) : x = x := rfl
theorem removed : True := True.intro
