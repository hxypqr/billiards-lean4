import Billiards.Angular
import Billiards.Averages
import Billiards.Bilinear
import Billiards.Calculus
import Billiards.Compactness
import Billiards.Covariance
import Billiards.Cutoff
import Billiards.Energy
import Billiards.Factor
import Billiards.Field
import Billiards.Fourier
import Billiards.Graph
import Billiards.Grid
import Billiards.Horizontal
import Billiards.Interior
import Billiards.Invariants
import Billiards.Koopman
import Billiards.LocalConstancy
import Billiards.Main
import Billiards.MeanZero
import Billiards.Mixing
import Billiards.Mollifier
import Billiards.Piston
import Billiards.Polygon
import Billiards.PolygonFlow
import Billiards.Polytope
import Billiards.Product
import Billiards.Reflection
import Billiards.Regular
import Billiards.Return
import Billiards.Rigidity
import Billiards.Rotation
import Billiards.Schur
import Billiards.Sections
import Billiards.Spatial
import Billiards.Spectral
import Billiards.Spectrum
import Billiards.Sphere
import Billiards.Transfer
import Billiards.Tubes
import Billiards.Velocity
import Billiards.WeakMixing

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
