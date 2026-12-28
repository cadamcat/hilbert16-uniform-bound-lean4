import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.DerivAtlasDef
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.Tails
/-! # The requests in the independent derivative rule

Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,245–313,356–402.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint
open Classical

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R S W : PacketRequest m n k b} {sign : Bool} {x y : PacketLabel m}

/-- A factor at the same level is requested on every listed or owned
occurrence of the output, 04-calculus.tex:95–109,245–313,356–402. -/
def DerivOccurrence (R S : PacketRequest m n k b) (sign : Bool) (x y : PacketLabel m) : Prop :=
  y.1 = x.1 ∧ ((sign, x) ∈ R.labels → (sign, y) ∈ S.labels) ∧
  ∀ owner region, (⟨sign, x, none, owner, region⟩ : PacketDomainUse m) ∈ R.domainUses →
    (⟨sign, y, none, owner, region⟩ : PacketDomainUse m) ∈ S.domainUses

/-- Owned uses stay on the same band or the same preceding fringe,
03-separation.tex:132–147 and 04-calculus.tex:95–109. -/
theorem DerivOccurrence.requested (h : DerivOccurrence R S sign x y)
    (hx : R.RequestedMainLabel sign x) : S.RequestedMainLabel sign y := by
  rcases hx with hl | ⟨⟨s, a, g, j, r⟩, hu, hb, hs, he, ho⟩
  · exact Or.inl (h.2.1 hl)
  · dsimp only at hb hs he
    subst g s a
    refine Or.inr ⟨_, h.2.2 j r hu, rfl, rfl, rfl, ?_⟩
    simpa only [PacketDomainUse.Owned, h.1] using ho

/-- The factor is used at the original point on its owner,
03-separation.tex:132–147 and 04-calculus.tex:95–109,356–402. -/
theorem DerivOccurrence.main (h : DerivOccurrence R S sign x y)
    {T : PacketTest F n b W} {z : ℂ} (hx : T.MainDemandAt R sign x z) :
    T.MainDemandAt S sign y z := by
  rcases hx with ⟨j, v, rfl, hl, hz⟩ | ⟨⟨s, a, g, j, r⟩, hu, hb, hs, he, ho, hz⟩
  · rcases y with ⟨i, w⟩
    have e : i = j.castSucc := h.1
    subst i
    exact Or.inl ⟨j, w, rfl, h.2.1 hl, hz⟩
  · dsimp only at hb hs he
    subst g s a
    refine Or.inr ⟨_, h.2.2 j r hu, rfl, rfl, rfl, ?_, hz⟩
    simpa only [PacketDomainUse.Owned, h.1] using ho

/-- This includes the coefficient factors in 04-calculus.tex:407–415. -/
theorem DerivOccurrence.loss (h : DerivOccurrence R S sign x y)
    {T : PacketTest F n b W} {z : ℂ} (hx : T.MainLossDemandAt R sign x z) :
    T.MainLossDemandAt S sign y z :=
  hx.imp h.main fun a => ⟨(congrArg Fin.val h.1).trans a.1, h.2.1 a.2⟩

variable {p : Fin m} {π : Space p.val} (V : PacketAtlas Tag F n b)
  (U : Fin m → PacketAtlas Tag F n b) (slot : ComplexDerivativeSlot (n+k))

/-- The direct slot derivative keeps the label and every owner,
04-calculus.tex:356–402. -/
theorem deriv_direct_occurrence (R : PacketRequest m n k b) :
    DerivOccurrence (tailRequested p π R)
      (tailRequested p π (derivTailRequest V U p π slot R)) sign x x := by
  refine ⟨rfl, ?_, fun _ _ h =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))⟩
  intro h
  rcases Finset.mem_union.mp h with h | h
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  · exact Finset.mem_union_right _ h

/-- The two inserted roots have level p. A mixed term lies strictly
above p, 04-calculus.tex:245–268,356–402. -/
theorem deriv_above_root {p : Fin m} {π : Space p.val} (hx : p.val < x.1.val) :
    DerivOccurrence (tailRequested p π R) R sign x x := by
  refine ⟨rfl, ?_, fun _ _ h => h⟩
  intro h
  rcases Finset.mem_union.mp h with h | h
  · exact h
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h <;>
      exact False.elim (hx.ne (congrArg (fun t : Bool × PacketLabel m => t.2.1.val) h).symm)

/-- Every factor under the tail prefix is read even when the symbol
factor vanishes, 04-calculus.tex:245–268,356–402. -/
theorem deriv_left_occurrence (R : PacketRequest m n k b)
    {q : Fin m} (hq : p ≤ q) (hl : q.val < x.1.val)
    {pr : Space x.1.val × Space x.1.val} (hpr : pr ∈ mixedFiber V U p π q sign x.1 x.2)
    (hp : UnderPrefix p π ⟨x.1, pr.1⟩) :
    DerivOccurrence (tailRequested p π R) (tailRequested p π (derivTailRequest V U p π slot R))
      sign x ⟨x.1, pr.1⟩ := by
  have item : (sign, (⟨x.1, pr.1⟩ : PacketLabel m)) ∈ derivTailFiberLabels V U p π (sign, x) := by
    refine List.mem_flatMap.mpr ⟨q, ?_, List.mem_map.mpr ⟨pr, ?_, rfl⟩⟩
    · exact List.mem_filter.mpr ⟨Finset.mem_toList.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩), decide_eq_true hl⟩
    · exact List.mem_filter.mpr ⟨Finset.mem_toList.mpr hpr, decide_eq_true hp⟩
  refine ⟨rfl, ?_, ?_⟩
  · intro hm
    have hr := (deriv_above_root (R := R) (sign := sign) (π := π) (x := x)
      (lt_of_le_of_lt (Fin.le_def.mp hq) hl)).2.1 hm
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (List.mem_toFinset.mpr
        (List.mem_flatMap.mpr ⟨_, Finset.mem_toList.mpr hr, item⟩))))
  · intro j r hu
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    exact List.mem_flatMap.mpr ⟨_, hu, List.mem_map.mpr ⟨_, item, rfl⟩⟩

/-- Every factor under the symbol prefix keeps its original owner,
04-calculus.tex:245–268,356–402. -/
theorem deriv_right_occurrence (R : PacketRequest m n k b)
    {q : Fin m} (hq : p ≤ q) (hl : q.val < x.1.val)
    {pr : Space x.1.val × Space x.1.val} (hpr : pr ∈ mixedFiber V U p π q sign x.1 x.2)
    (hp : UnderPrefix q 0 ⟨x.1, pr.2⟩) :
    DerivOccurrence (tailRequested p π R) (requestedTailRequest q (derivSymbolRequest V U p π q R))
      sign x ⟨x.1, pr.2⟩ := by
  have item : (sign, (⟨x.1, pr.2⟩ : PacketLabel m)) ∈ derivSymbolFiberLabels V U p π q (sign, x) := by
    unfold derivSymbolFiberLabels
    rw [ite_eq_left hl]
    exact List.mem_map.mpr ⟨pr, List.mem_filter.mpr
      ⟨Finset.mem_toList.mpr hpr, decide_eq_true hp⟩, rfl⟩
  refine ⟨rfl, ?_, ?_⟩
  · intro hm
    have hr := (deriv_above_root (R := R) (sign := sign) (π := π) (x := x)
      (lt_of_le_of_lt (Fin.le_def.mp hq) hl)).2.1 hm
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr
      (List.mem_flatMap.mpr ⟨_, Finset.mem_toList.mpr hr, item⟩)))
  · intro j r hu
    exact List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨_, hu, List.mem_map.mpr ⟨_, item, rfl⟩⟩)

end Hilbert16.OwningSymbols
