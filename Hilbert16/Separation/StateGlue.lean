import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.RawLogarithms
import Hilbert16.Separation.StateSeams
/-!
# Gluing band functions by the seams of a state

The seam cutoff of a join, extended by its constant outer values beyond the
collar edges, and the successive interpolation of band functions through the
joins below level `p`: the coupled value and the coupled rates of a state are
such gluings of its pieces and of its band scales.
Source: 03-separation.tex:270–294.
-/

noncomputable section

namespace Hilbert16.Separation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {T : PacketTest F n b R} {H : RateThreshold m}
  {p : Fin m}

open scoped Classical in
/-- The seam cutoff of the join `j`, extended by `0` below and `1` above its collar.
Source: 03-separation.tex:280–284. -/
def StateSeams.extended (σ : StateSeams T H p) (sign : Bool) (j : Fin m) (hj : j < p)
    (z : ℂ) : ℂ :=
  if signedHeight sign z ≤ (T.geometry.room sign j).good z.re -
      (T.geometry.room sign j).collarWidth z.re then 0
  else if (T.geometry.room sign j).good z.re + (T.geometry.room sign j).collarWidth z.re ≤
      signedHeight sign z then 1
  else (σ.rule sign j hj).value z

/-- The gluing of band functions `v j` through the seams of the joins below `p`.
Source: 03-separation.tex:270–294. -/
def StateSeams.glue (σ : StateSeams T H p) (sign : Bool) (v : Fin m → ℂ → ℂ)
    (z : ℂ) : ℂ :=
  successiveInterpolation (fun a => if h : a < m then v ⟨a, h⟩ z else 0)
    (fun a => if h : a < p.val then σ.extended sign ⟨a, h.trans p.isLt⟩ h z else 0) p.val

end Hilbert16.Separation
