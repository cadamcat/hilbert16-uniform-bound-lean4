import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayInverse
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.ArrayRules
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.ScheduledPrefixBudget
import Hilbert16.CleanRoom.Calculus.ScheduledPrefixRaw
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Restriction to announced raw factors

Leave the representatives of the selected exponents unchanged and
give the others empty domains. The reading then takes value zero on
those terms. The finite prefix calculation identifies every output
whose projected inputs are retained, as a function on all points.
Source: `04-calculus.tex:245–306,968–977,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}

section Mask

variable {σ : Type} {At : σ → PacketAtlas Tag F n b} {sign : Bool} {p : Fin (m + 1)}
  {keep : FlagExponent m → Prop}

open Classical in
def Reading.restrictExponents (ρ : Reading At sign p) (keep : FlagExponent m → Prop) :
    Reading At sign p where
  tag := ρ.tag
  rep s α := if keep (ofPrefix p α) then ρ.rep s α else ∅
  same s α r h := by
    split_ifs at h
    · exact ρ.same s α r h
    · exact (notMem_empty _ h).elim

theorem Reading.restrict_value (ρ : Reading At sign p) (s : σ) (α : Space p.val)
    (active : keep (ofPrefix p α)) :
    Reading.value s α (ρ.restrictExponents keep) = Reading.value s α ρ := by
  have reps : (ρ.restrictExponents keep).rep s α = ρ.rep s α := ite_eq_left active
  funext x
  by_cases hx : x ∈ Reading.domain s α ρ
  · obtain ⟨r, hr, hxr⟩ := hx
    have mem : r ∈ (ρ.restrictExponents keep).rep s α := reps.symm ▸ hr
    rw [Reading.value_eq mem hxr, Reading.value_eq hr hxr]
  · have out : x ∉ Reading.domain s α (ρ.restrictExponents keep) := by
      rwa [Reading.domain, reps]
    simp only [Reading.value, dite_eq_right hx, dite_eq_right out]

theorem Reading.restrict_zero (ρ : Reading At sign p) (s : σ) (α : Space p.val)
    (absent : ¬ keep (ofPrefix p α)) :
    Reading.value s α (ρ.restrictExponents keep) = 0 := by
  have reps : (ρ.restrictExponents keep).rep s α = ∅ := ite_eq_right absent
  funext x
  have out : x ∉ Reading.domain s α (ρ.restrictExponents keep) := by
    simp [Reading.domain, reps]
  exact dite_eq_right out

theorem Reading.restrict_base (ρ : Reading At sign p) (s : σ) (base : keep 0) :
    Reading.value s 0 (ρ.restrictExponents keep) = Reading.value s 0 ρ :=
  ρ.restrict_value _ _ (by rwa [ofPrefix_zero])

end Mask

variable {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u))
  (sign : Bool) (p : Fin (m + 1))

local notation "sources" => sourceAtlas symbols A
local notation "Read" => Readings sources sign p

theorem zeroJacobian_restrict {keep : FlagExponent m → Prop} (base : keep 0) (ρ : Reading sources sign p) :
    zeroJacobian symbols A sign p (ρ.restrictExponents keep) = zeroJacobian symbols A sign p ρ := by
  let ev (r : Reading sources sign p) := Pi.evalRingHom (fun _ : Reading sources sign p => ComplexSpace ((n + q) + k) → ℂ) r
  change ev (ρ.restrictExponents keep) (Matrix.det _) = ev ρ (Matrix.det _)
  refine ((ev _).map_det _).trans (Eq.trans ?_ ((ev _).map_det _).symm)
  refine congrArg Matrix.det (funext fun r => funext fun l => ?_)
  have eq := rawArray_of_mem (At := sources) (sign := sign) (p := p) (s := .equation r) (L := nonnegExponents m)
    ⟨zero_reached _ _ _, (nonnegExponents m).zero_mem⟩
  change wirt (unknownCoordinate n k l) (((openRules symbols A sign p).equation r).coeff 0 (ρ.restrictExponents keep)) =
    wirt (unknownCoordinate n k l) (((openRules symbols A sign p).equation r).coeff 0 ρ)
  have old : ((openRules symbols A sign p).equation r).coeff 0 = Reading.value (.equation r) 0 := by
    rwa [prefixOf_zero] at eq
  rw [old, Reading.restrict_base _ _ base]

def restrictionRing (i : PrefixBudget m) : Subring Read where
  carrier := {f | ∀ keep : FlagExponent m → Prop, keep 0 →
    (∀ ν, i.Admits ν → keep ν) → ∀ ρ, f (ρ.restrictExponents keep) = f ρ}
  zero_mem' := fun _ _ _ _ => rfl
  one_mem' := fun _ _ _ _ => rfl
  add_mem' := fun hf hg keep base use ρ => congrArg₂ (· + ·) (hf keep base use ρ) (hg keep base use ρ)
  neg_mem' := fun hf keep base use ρ => congrArg Neg.neg (hf keep base use ρ)
  mul_mem' := fun hf hg keep base use ρ => congrArg₂ (· * ·) (hf keep base use ρ) (hg keep base use ρ)

theorem seriesValue_restricted (clean : Bool) :
    ∃ items : ℕ → FlagExponent m → Finset (FlagExponent m),
      ∀ α, seriesValue symbols A clean sign p α ∈ restrictionRing symbols A sign p
        (fun r => items r (cut r (ofPrefix p α))) := by
  apply PrefixBudget.reexpand
  · exact fun _ _ _ _ _ _ => rfl
  · intro l i x h keep base use ρ
    exact congrArg (wirt (unknownCoordinate n k l)) (h keep base use ρ)
  · intro i keep base use ρ
    exact funext fun x => congrArg Inv.inv (congrFun (zeroJacobian_restrict symbols A sign p base ρ) x)
  · intro s hs ν label i admit keep _ use ρ
    exact ρ.restrict_value s _ (by rw [ofPrefix_prefixOf, label.1.1]; exact use ν admit)

#print axioms Reading.restrict_value
#print axioms Reading.restrict_zero
#print axioms zeroJacobian_restrict
#print axioms seriesValue_restricted

end Hilbert16.CleanRoom.Series
