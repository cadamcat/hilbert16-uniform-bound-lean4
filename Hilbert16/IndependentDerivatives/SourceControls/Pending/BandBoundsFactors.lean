import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.Tails
/-! # Source factors through explicit band assembly

Source: 03-separation.tex:91–112,174–204; 04-calculus.tex:356–402,407–452.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols

local instance (priority := low) : ∀ p : Prop, Decidable p := Classical.propDecidable

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem le_min_foldl {W : ℝ} :
    ∀ (xs : List ℝ) (base : ℝ), W ≤ base → (∀ x ∈ xs, W ≤ x) → W ≤ xs.foldl min base
  | [], base, hb, _ => hb
  | y :: ys, base, hb, hx => by
    rw [List.foldl_cons]
    apply le_min_foldl ys (min base y)
    · exact le_min hb (hx y (List.mem_cons.mpr (Or.inl rfl)))
    · intro x hx'
      exact hx x (List.mem_cons.mpr (Or.inr hx'))

open private realSup le_realSup_base le_realSup_of_mem realSup_lt
  from Hilbert16.OwningSymbols.Pending.BandTailCore

/-- The selected factors on all bands give one positive comparison for
the grafted evaluation. Its reserve is the maximum of the finitely many
reserves. A source contributes only on the part of its original occurrence
where the combined comparison holds.
Source: 03-separation.tex:91–147,174–205 and 04-calculus.tex:356–402,407–429. -/
theorem bandBoundsFromInputs_factor_output
    {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R)
    (W : PacketRequest m n k b) (hW : (bandDemand BA RE R hR).Refines W) (ι : Type)
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (B : DifferentiatedPacketBounds A E)
    (Bre : OwningSymbols.TailBoundsOn (bandPart i π R) BA.atlas A E B
      (fun a => reEval BA RE R hR W hW (A.test a) (E a)))
    (Bch : ∀ a (ha : a ∈ bandChildKeys i R),
      OwningSymbols.TailBoundsOn
        (tailRequested ⟨i.val + 1, hi⟩ (Fin.snoc π a) (childReq i π a R))
        (BD.tail a).atlas A E B
        (fun t => childEval BA RE R hR a ha W hW (A.test t) (E t)))
    (theta : ℝ) (hroot : TailSourceFactorOutput B Bre.toTailLabelBoundsOn theta)
    (hchild : ∀ a ha, TailSourceFactorOutput B (Bch a ha).toTailLabelBoundsOn theta) :
    TailSourceFactorOutput B
      (bandBoundsFromInputs BA RE R hR W hW ι A E B Bre Bch).toTailLabelBoundsOn theta := by
  obtain ⟨r, hr, hlt, join⟩ := hroot.reserve_dominates
  let rc := fun a ha => (hchild a ha).reserve_dominates.choose
  have spec := fun a ha => (hchild a ha).reserve_dominates.choose_spec
  let children := (bandChildKeys i R).attach.map fun t => rc t.1 t.2
  let reserve := realSup r children
  have root_le : r ≤ reserve := le_realSup_base _ _
  have child_le (a) (ha : a ∈ bandChildKeys i R) : rc a ha ≤ reserve :=
    le_realSup_of_mem _ _ (List.mem_map.mpr ⟨⟨a, ha⟩, List.mem_attach _ ⟨a, ha⟩, rfl⟩)
  have reserve_lt : reserve < 1 := realSup_lt hlt (by
    intro x hx
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    exact (spec t.1 t.2).2.1)
  refine ⟨hroot.factor_nonnegative, ?_, ⟨reserve, hr.trans root_le, reserve_lt, ?_⟩, ?_⟩
  · apply le_min_foldl _ _ hroot.common_precision
    intro x hx
    rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
    exact (hchild t.1 t.2).common_precision
  · intro mem sign j α ha word hw direction
    dsimp only [bandBoundsFromInputs]
    by_cases hj : j.val = i.val
    · rw [dite_eq_left hj]
      dsimp only
      have haD := bandPart_requested ha hj
      intro q node hn
      obtain ⟨s, hm, hi', hs, hb, active, pay⟩ :=
        join mem sign j α haD word hw direction q node hn
      refine ⟨s, hm, hi', hs, hb, ?_, ?_⟩
      · intro z hz
        exact active ⟨⟨⟨hz.1.1.1, hz.1.1.2.1, fun e he =>
          hz.1.1.2.2 e (List.mem_append_left _ (List.mem_append_right _ he))⟩,
          bandPart_occurrence hz.1.2 hj⟩, hz.2⟩
      · let src := (Bre.sources mem sign j α haD word hw direction).source q
        exact pay.trans (mul_le_mul_of_nonneg_right root_le
          (mul_nonneg src.precision_positive.le src.costLower_positive.le))
    · rw [dite_eq_right hj]
      by_cases hj' : i.val < j.val
      · rw [dite_eq_left hj']
        let β : PacketLabel m := ⟨j.castSucc, α⟩
        let a := β.2 ⟨i.val, hj'⟩
        by_cases hin : InChild i π a β
        · rw [dite_eq_left hin]
          dsimp only
          have ha' := (bandChild_requested hi ha hin).1
          have hc := (bandChild_requested hi ha hin).2
          intro q node hn
          obtain ⟨s, hm, hi', hs, hb, active, pay⟩ :=
            (spec a ha').2.2 mem sign j α hc word hw direction q node hn
          refine ⟨s, hm, hi', hs, hb, ?_, ?_⟩
          · intro z hz
            exact active ⟨⟨⟨hz.1.1.1, hz.1.1.2.1, fun e he =>
              hz.1.1.2.2 e (List.mem_append_right _ (List.mem_flatMap_of_mem
                (List.mem_attach (bandChildKeys i R) ⟨a, ha'⟩) he))⟩,
              bandChild_occurrence hi hz.1.2 hin⟩, hz.2⟩
          · let src := ((Bch a ha').sources mem sign j α hc word hw direction).source q
            exact pay.trans (mul_le_mul_of_nonneg_right (child_le a ha')
              (mul_nonneg src.precision_positive.le src.costLower_positive.le))
        · rw [dite_eq_right hin]
          intro q
          exact q.elim0
      · rw [dite_eq_right hj']
        intro q
        exact q.elim0
  · intro mem sign j α ha word hw direction
    dsimp only [bandBoundsFromInputs]
    by_cases hj : j.val = i.val
    · rw [dite_eq_left hj]
      dsimp only
      have haD := bandPart_requested ha hj
      intro q
      obtain ⟨s, hi', hs, hb, mech, cost, prec, lower, active⟩ :=
        hroot.sources_retained mem sign j α haD word hw direction q
      refine ⟨s, hi', hs, hb, mech, cost, prec, lower, ?_⟩
      intro z hz
      exact active ⟨⟨⟨hz.1.1.1, hz.1.1.2.1, fun e he =>
        hz.1.1.2.2 e (List.mem_append_left _ (List.mem_append_right _ he))⟩,
        bandPart_occurrence hz.1.2 hj⟩, hz.2⟩
    · rw [dite_eq_right hj]
      by_cases hj' : i.val < j.val
      · rw [dite_eq_left hj']
        let β : PacketLabel m := ⟨j.castSucc, α⟩
        let a := β.2 ⟨i.val, hj'⟩
        by_cases hin : InChild i π a β
        · rw [dite_eq_left hin]
          dsimp only
          have ha' := (bandChild_requested hi ha hin).1
          have hc := (bandChild_requested hi ha hin).2
          intro q
          obtain ⟨s, hi', hs, hb, mech, cost, prec, lower, active⟩ :=
            (hchild a ha').sources_retained mem sign j α hc word hw direction q
          refine ⟨s, hi', hs, hb, mech, cost, prec, lower, ?_⟩
          intro z hz
          exact active ⟨⟨⟨hz.1.1.1, hz.1.1.2.1, fun e he =>
            hz.1.1.2.2 e (List.mem_append_right _ (List.mem_flatMap_of_mem
              (List.mem_attach (bandChildKeys i R) ⟨a, ha'⟩) he))⟩,
            bandChild_occurrence hi hz.1.2 hin⟩, hz.2⟩
        · rw [dite_eq_right hin]
          intro q
          exact q.elim0
      · rw [dite_eq_right hj']
        intro q
        exact q.elim0

end Hilbert16.IndependentDerivatives
