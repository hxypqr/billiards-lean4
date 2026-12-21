/-! A first check on two disjoint copies of a set, before gluing their boundaries. -/

namespace Billiards

universe u
variable {α : Type u}

/-- Exchange the copies while preserving the base point. -/
def swapCopies (p : α × Bool) : α × Bool := (p.1, !p.2)

@[simp] theorem swapCopies_twice (p : α × Bool) :
    swapCopies (swapCopies p) = p := by
  obtain ⟨x, b⟩ := p
  cases b <;> rfl

theorem swapCopies_ne_self (p : α × Bool) : swapCopies p ≠ p := by
  obtain ⟨x, b⟩ := p
  cases b <;> intro h <;> cases h

end Billiards
