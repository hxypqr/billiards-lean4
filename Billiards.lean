import Billiards.Angular
import Billiards.Averages
import Billiards.Bilinear
import Billiards.Calculus
import Billiards.Compactness
import Billiards.Cutoff
import Billiards.Energy
import Billiards.Field
import Billiards.Grid
import Billiards.Horizontal
import Billiards.Koopman
import Billiards.Piston
import Billiards.Polygon
import Billiards.Reflection
import Billiards.Return
import Billiards.Rigidity
import Billiards.Rotation
import Billiards.Spectral
import Billiards.Transfer
import Billiards.Velocity

/-! Import the checked analysis and geometry modules for both papers. -/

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
