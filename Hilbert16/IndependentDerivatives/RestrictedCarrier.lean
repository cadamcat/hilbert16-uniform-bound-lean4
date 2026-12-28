import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # The chart of a restricted core

A restriction of a packet core has the same backgrounds and the same real determinations on its smaller real
room. Its real backgrounds are therefore those of the original core, and it keeps the chart of the data.
Source: `04-calculus.tex:36–57,95–109,223–241`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C D : PacketCore Tag F n b}

/-- Representatives of one lifted function at one determination and one point have one value. -/
private theorem value_at {N : ℕ} {f g : LiftedFunction Tag N} (same : g = f) {s t : Tag} (lift : s = t)
    {x : ComplexSpace N} (r : RepresentativeAt g s x) (r' : RepresentativeAt f t x) : r.value = r'.value := by
  subst same
  subst lift
  exact g.overlap r.representative r'.representative (r.same_lift.trans r'.same_lift.symm)
    ⟨r.contains, r'.contains⟩

/-- The real scales of a restriction are those of the original core. Source: `04-calculus.tex:95–109`. -/
theorem PacketRestriction.realScale_eqOn (H : PacketRestriction C D) :
    Set.EqOn D.realScaleFunction C.realScaleFunction D.realDomain := by
  intro x inside
  have old := H.real_subset inside
  have band : D.firstBand = C.firstBand := Fin.ext (D.firstBand_zero.trans C.firstBand_zero.symm)
  funext i
  rw [D.realScale_identity x inside i, C.realScale_identity x old i]
  exact congrArg (fun z : ℂ => Real.exp z.re) (value_at (by rw [H.logarithm, band]) (congrFun H.lift x)
    (D.realLogarithm x inside i) (C.realLogarithm x old i))

/-- The real backgrounds of a restriction are those of the original core. Source: `04-calculus.tex:95–109`. -/
theorem PacketRestriction.realBackground_eqOn (H : PacketRestriction C D) :
    Set.EqOn D.realBackgroundFunction C.realBackgroundFunction D.realDomain := by
  intro x inside
  have old := H.real_subset inside
  have band : D.firstBand = C.firstBand := Fin.ext (D.firstBand_zero.trans C.firstBand_zero.symm)
  funext i
  have same := value_at (by rw [H.background, band]) (congrFun H.lift x) (D.realBackground x inside i)
    (C.realBackground x old i)
  exact congrArg Complex.re ((D.realBackground_identity x inside i).symm.trans
    (same.trans (C.realBackground_identity x old i)))

/-- A restriction keeps the chart of the data. Source: `04-calculus.tex:36–57,223–241`. -/
def FamilyCarrier.restrict (V : FamilyCarrier C) (H : PacketRestriction C D) : FamilyCarrier D :=
  V.transfer D H.real_subset H.realScale_eqOn H.realBackground_eqOn

#print axioms PacketRestriction.realScale_eqOn
#print axioms PacketRestriction.realBackground_eqOn

end Hilbert16.Blueprint
