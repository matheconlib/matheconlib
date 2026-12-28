module
public section
theorem source (x : Nat) : x = x := rfl
theorem Other.source : True := True.intro
private theorem hidden : True := True.intro
theorem changed (x : Nat) : x = x := rfl
theorem renamed (x : Nat) : x = x := rfl
theorem consumer (x : Nat) : x = x := rfl
theorem removed : True := True.intro
