import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CollectedNames
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExponentSpan
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.HalfExponent
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.OrdinaryCharge
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.SignedGenerators
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StoredTaylorUnit
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.ThicknessReference
/-! # The same monomial generators on every center hit

The selected clocks need not agree. Read each monomial on the
zero section of the same ambient chart, remove the regular unit
of the width and use the order inequality on the flag. This
transfers the test on each of the finitely many initial exponents
in both directions.
Source: `05-elimination.tex:233–245,283–306,405–435,439–450`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {K : Segment Y J E} {M : Layout K e r} {S : LiftRequest X I M}
  {α : Space I.m}

theorem centerCharge_iff_section :
    R.centerCharge α ↔ Factors.moderate α (I.field.scale ∘ R.zeroHit) R.referenceTransverse := by
  have h := R.augmented.2.2.2.1
  have same := h.current.choose
  have eq (i : ℕ) : monomialValue J.field (α ∘ Fin.cast same) (R.hit i) =
      monomialValue I.field α (R.zeroHit i) := by
    rw [zeroHit, Endpoint.inputAt_trans h C.earlier, Function.comp_apply]
    exact h.monomial_back same α _ (C.earlier.inside _ (D.anchors.admissible i))
  constructor
  · intro test
    obtain ⟨B, bounds⟩ := test same.symm
    refine ⟨B, ?_⟩
    filter_upwards [bounds] with i hi
    exact ⟨hi.1.trans_eq (eq i), hi.2.trans_eq (congrArg Inv.inv (eq i))⟩
  · rintro ⟨B, bounds⟩ _
    refine ⟨B, ?_⟩
    filter_upwards [bounds] with i hi
    exact ⟨hi.1.trans_eq (eq i).symm, hi.2.trans_eq (congrArg Inv.inv (eq i).symm)⟩

theorem centerCharge.transfer (calculus : Packages.FormulaPacketClosure source)
    (mode : R.mode = S.mode) (width : R.width = S.width) (paid : R.centerCharge α) :
    S.centerCharge α := by
  obtain ⟨B, both⟩ := centerCharge_iff_section.mp paid
  have move (γ : Space I.m) (bound : ∀ᶠ i in atTop,
      R.referenceTransverse i ^ B ≤ monomialValue I.field γ (R.zeroHit i)) :
      ∀ᶠ i in atTop, S.referenceTransverse i ^ (B + 2) ≤ monomialValue I.field γ (S.zeroHit i) := by
    have h := R.augmented.2.2.2.1.trans C.earlier
    have g := S.augmented.2.2.2.1.trans K.earlier
    simp only [← R.zeroHit_width] at bound
    have shifted := h.width_lower_transfer (γ := γ) (B := B) g calculus R.regular R.power_pos bound
    filter_upwards [shifted] with i hi
    change (R.width.current I (S.zeroHit i) ^ R.mode.power) ^ (B + 2) ≤ _ at hi
    rwa [width, mode, S.zeroHit_width] at hi
  have upper := move (-α) (by
    filter_upwards [both] with i hi
    exact hi.2.trans_eq (Factors.exponential_neg α (I.field.scale (R.zeroHit i))).symm)
  refine centerCharge_iff_section.mpr ⟨B + 2, ?_⟩
  filter_upwards [move α (both.mono fun _ h => h.1), upper] with i hi hn
  exact ⟨hi, hn.trans_eq (Factors.exponential_neg α (I.field.scale (S.zeroHit i)))⟩

theorem fixedSeeds_eq (calculus : Packages.FormulaPacketClosure source)
    (mode : R.mode = S.mode) (width : R.width = S.width) : R.fixedSeeds = S.fixedSeeds := by
  ext γ
  rw [mem_fixedSeeds, mem_fixedSeeds, seedList, seedList, width]
  exact and_congr_right fun _ => ⟨centerCharge.transfer calculus mode width,
    centerCharge.transfer calculus mode.symm width.symm⟩

theorem generatorList_eq (calculus : Packages.FormulaPacketClosure source)
    (mode : R.mode = S.mode) (width : R.width = S.width) (fixed : PrefixData J) :
    R.generatorList fixed = S.generatorList fixed := by
  rw [generatorList, generatorList, fixedSeeds_eq calculus mode width]

#print axioms centerCharge_iff_section
#print axioms centerCharge.transfer
#print axioms fixedSeeds_eq
#print axioms generatorList_eq

end Hilbert16.CleanRoom.LiftRequest
