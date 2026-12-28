import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.DataPlan
/-!
# The regime of the derivative core

Source: 03-separation.tex:78–112; 04-calculus.tex:34–77,95–127,223–241.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/- Proof sketch. Take `D.regime` (`point`, `ordinary_converges`, `flag`, `flag_saturated`
unchanged); `admissible q := K.room (D.regime.admissible q)`. `flag_scale`/`flag_background`:
`K.core.realLogarithm`/`realBackground` are representatives of `K.core.logarithm`/`background`
at `K.core.realLift`, equal to `C`'s by `K.restriction.logarithm`, `.background`, `.lift`; the
first bands agree (`firstBand_zero`, `Fin.ext`); values agree by `LiftedFunction.overlap` (same
tag) at the real point. Compare `Hilbert16/OrdinaryPacketPackages/Affine/Anchors.lean:79`
(`pushRegime`) for the same transport. -/
/-- Two representatives of one lifted function at one point, with equal lifts,
have equal values. -/
private theorem representative_value_of_eq {N : ℕ} {g : LiftedFunction Tag N}
    {l l' : Tag} {x x' : ComplexSpace N} (r : RepresentativeAt g l x)
    (r' : RepresentativeAt g l' x') (hl : l = l') (hx : x = x') : r.value = r'.value := by
  cases hl
  cases hx
  exact g.overlap r.representative r'.representative
    (r.same_lift.trans r'.same_lift.symm) ⟨r.contains, r'.contains⟩

/-- Transporting a representative along an equality of lifted functions keeps its value. -/
private theorem representative_value_cast_function {N : ℕ} {g g' : LiftedFunction Tag N}
    {l : Tag} {x : ComplexSpace N} (eqn : g = g') (r : RepresentativeAt g l x) :
    (eqn ▸ r : RepresentativeAt g' l x).value = r.value := by
  cases eqn
  rfl

/-- The derivative core's real logarithm at a real point is the packet's. -/
private theorem core_realLogarithm_value (K : DerivativeConstruction C S slot)
    (x : Space (n + k)) (hx : x ∈ C.realDomain) (i : Fin m) :
    (K.core.realLogarithm x (K.room hx) i).value = (C.realLogarithm x hx i).value := by
  have hband : K.core.firstBand = C.firstBand :=
    Fin.ext (K.core.firstBand_zero.trans C.firstBand_zero.symm)
  have hg : K.core.logarithm true K.core.firstBand i = C.logarithm true C.firstBand i :=
    (congrArg (fun L : Bool → Fin m → Fin m → LiftedFunction Tag (n + k) =>
      L true K.core.firstBand i) K.restriction.logarithm).trans
      (congrArg (fun t => C.logarithm true t i) hband)
  have hl : K.core.realLift x = C.realLift x := congrFun K.restriction.lift x
  have hcast : ((hg ▸ K.core.realLogarithm x (K.room hx) i :
      RepresentativeAt (C.logarithm true C.firstBand i) (K.core.realLift x)
        (fun j => (x j : ℂ)))).value =
      (K.core.realLogarithm x (K.room hx) i).value :=
    representative_value_cast_function hg (K.core.realLogarithm x (K.room hx) i)
  rw [← hcast]
  exact representative_value_of_eq _ (C.realLogarithm x hx i) hl rfl

/-- The derivative core's real background at a real point is the packet's. -/
private theorem core_realBackground_value (K : DerivativeConstruction C S slot)
    (x : Space (n + k)) (hx : x ∈ C.realDomain) (i : Fin m) :
    (K.core.realBackground x (K.room hx) i).value = (C.realBackground x hx i).value := by
  have hband : K.core.firstBand = C.firstBand :=
    Fin.ext (K.core.firstBand_zero.trans C.firstBand_zero.symm)
  have hg : K.core.background true K.core.firstBand i = C.background true C.firstBand i :=
    (congrArg (fun L : Bool → Fin m → Fin m → LiftedFunction Tag (n + k) =>
      L true K.core.firstBand i) K.restriction.background).trans
      (congrArg (fun t => C.background true t i) hband)
  have hl : K.core.realLift x = C.realLift x := congrFun K.restriction.lift x
  have hcast : ((hg ▸ K.core.realBackground x (K.room hx) i :
      RepresentativeAt (C.background true C.firstBand i) (K.core.realLift x)
        (fun j => (x j : ℂ)))).value =
      (K.core.realBackground x (K.room hx) i).value :=
    representative_value_cast_function hg (K.core.realBackground x (K.room hx) i)
  rw [← hcast]
  exact representative_value_of_eq _ (C.realBackground x hx i) hl rfl

/-- The regime of the packet is a regime of the derivative core: the real points, real lift,
backgrounds and logarithms are the packet's.
Source: 03-separation.tex:78–112; 04-calculus.tex:95–100. -/
theorem derivRegime (D : PacketData C) (K : DerivativeConstruction C S slot) :
    Nonempty (PacketRegimeWitness K.core) := by
  refine ⟨{
    point := D.regime.point
    admissible := fun q => K.room (D.regime.admissible q)
    ordinary_converges := D.regime.ordinary_converges
    flag := D.regime.flag
    flag_saturated := D.regime.flag_saturated
    flag_scale := fun q i => ?_
    flag_background := fun q i => ?_ }⟩
  · rw [D.regime.flag_scale q i]
    exact congrArg (fun v : ℂ => Real.exp v.re)
      (core_realLogarithm_value K (D.regime.point q) (D.regime.admissible q) i).symm
  · rw [D.regime.flag_background q i]
    exact congrArg (fun v : ℂ => v.re)
      (core_realBackground_value K (D.regime.point q) (D.regime.admissible q) i).symm

end Hilbert16.IndependentDerivatives
