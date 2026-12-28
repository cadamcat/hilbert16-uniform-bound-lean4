import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.TerminalChildCouplingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.RootTargets.RootRequest
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # Finite demands of the child at its selected contours -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- A child with a separately controlled remainder needs the inherited
labels and the selected two raw labels. Its transition still includes
every term of the canonical truncation. Source: 03-separation.tex:1053–1115;
04-calculus.tex:504–534. -/
def childRequestAtNamed (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    (p : Fin m) (ell : Space m) (a ε : ℝ) (positive : 0 < ε) : PacketRequest m n k b := by
  classical
  exact { childRequestAt C R p ell a ε positive with
    labels := R.labels ∪ {(true, PacketLabel.child p (prefixCoefficients ell p) a),
      (false, PacketLabel.child p (prefixCoefficients ell p) a)} }

/-- The smaller demand can be read on any response covering the full
child request. -/
theorem childRequestAtNamed_refines (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    (p : Fin m) (ell : Space m) (a ε : ℝ) (positive : 0 < ε) :
    (childRequestAtNamed C R p ell a ε positive).Refines (childRequestAt C R p ell a ε positive) := by
  classical
  refine ⟨?_, ?_⟩
  · intro l asked
    rcases Finset.mem_union.mp asked with old | selected
    · exact Finset.mem_union.mpr (Or.inl old)
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl selected)))
  · exact (childRequestAt C R p ell a ε positive).refines_refl.2

/-- The selected raw labels and transition budgets in the smaller
request do not depend on the derivative core's formal remainder terms. -/
theorem childRequestAtNamed_eq (C K : PacketCore Tag F n b) (R : PacketRequest m n k b)
    (p : Fin m) (ell : Space m) (a ε : ℝ) (positive : 0 < ε) :
    childRequestAtNamed C R p ell a ε positive = childRequestAtNamed K R p ell a ε positive := rfl

theorem childRequestAtNamed_refinesExceptAngles {R W : PacketRequest m n k b}
    {p : Fin m} {ell : Space m} {a ε : ℝ} {positive : 0 < ε}
    (h : (childRequestAt C R p ell a ε positive).RefinesExceptAngles W) :
    (childRequestAtNamed C R p ell a ε positive).RefinesExceptAngles W :=
  ⟨(childRequestAtNamed_refines C R p ell a ε positive).1.trans h.labels,
    h.joins, h.words, h.uses, h.side, h.transitions, h.normalizations, h.jet, h.taylor,
    h.backstep, h.smaller, h.larger, h.named⟩

/-- The child uses the preceding prefix's labels and normalizations and
its own side, order and collar window. No upper-angle comparison is needed
for these request facts. Source: 03-separation.tex:91–112,270–294,1065–1116. -/
theorem working_child_request_facts_atNamedContours {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : TerminalWorkingPrefix D p ell) (a ε : ℝ) (hε : 0 < ε) (hp : p.val + 1 < m)
    {R'' : PacketRequest m n k b} (S' : ControlledHistoryFamily D R'')
    (hrefines : (childRequestAtNamed C P.request p ell a ε hε).RefinesExceptAngles R'')
    (hwindow : P.request.collarWindowConstant ≤ R''.collarWindowConstant)
    (hjoins : R''.retainedJoins = insert p P.request.retainedJoins) :
    (∀ sign (j : Fin m), j ≤ ⟨p.val + 1, hp⟩ →
      (sign, ⟨j.castSucc, prefixCoefficients (Function.update ell p a) j⟩) ∈ R''.labels) ∧
    (∀ j, j < (⟨p.val + 1, hp⟩ : Fin m) → j ∈ R''.retainedJoins) ∧
    (∀ j : Fin m, j ≤ ⟨p.val + 1, hp⟩ → ∃ rs : List (NormalizationRequest m),
      (∀ r ∈ rs, r ∈ R''.normalizations ∧ r.band = j) ∧
        ∀ l, (rs.map (fun r => r.exponent l)).sum =
          if j ≤ l ∧ l < ⟨p.val + 1, hp⟩ then Function.update ell p a l else 0) ∧
    [] ∈ R''.derivatives ∧
    (∀ slot : ComplexDerivativeSlot (n + k), [slot] ∈ R''.derivatives) ∧
    2 ≤ R''.taylorOrder ∧ 2 ≤ R''.collarWindowConstant ∧
    RootTargets.leadingSideWeight F ≤ R''.minimumSideWeight ∧
    (∀ q, 2 + (∑ j, |Function.update ell p a j|) ≤ (S'.family.test q).geometry.sideWeight) ∧
    (∀ j ∈ R''.retainedJoins, j < (⟨p.val + 1, hp⟩ : Fin m)) := by
  classical
  let q : Fin m := ⟨p.val + 1, hp⟩
  let ell' : Space m := Function.update ell p a
  have hmember : (D.pathSupply.state (P.member 0).history).request = P.request := by
    change (P.member 0).request = P.request
    exact P.coupling.selection.request 0
  rcases hrefines with
    ⟨hlabels, hretained, hderivatives, _, hweight, _, hnormalizations, _, htaylor,
      _, _, _⟩
  have hprefix (j : Fin m) (hj : j ≤ p) :
      prefixCoefficients ell' j = prefixCoefficients ell j := by
    funext i
    dsimp [prefixCoefficients, ell']
    have hne : (⟨i.val, lt_trans i.isLt j.isLt⟩ : Fin m) ≠ p := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
      omega
    simp [Function.update_of_ne hne]
  have hchildLabel :
      (⟨q.castSucc, prefixCoefficients ell' q⟩ : PacketLabel m) =
        PacketLabel.child p (prefixCoefficients ell p) a := by
    simpa [q, ell'] using (child_label_next_prefix p ell a hp).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro sign j hj
    by_cases hjp : j ≤ p
    · have hraw := (P.member 0).control.raw_labels sign j hjp
      rw [hmember] at hraw
      have hraw' :
          (sign, (⟨j.castSucc, prefixCoefficients ell' j⟩ : PacketLabel m)) ∈
            (childRequestAtNamed C P.request p ell a ε hε).labels := by
        change (sign, (⟨j.castSucc, prefixCoefficients ell' j⟩ : PacketLabel m)) ∈
          P.request.labels ∪ _
        apply Finset.mem_union.mpr
        left
        simpa [hprefix j hjp] using hraw
      exact hlabels hraw'
    · have hjq : j = q := by
        have hjval : j.val ≤ p.val + 1 := by
          change j.val ≤ p.val + 1 at hj
          exact hj
        have hnot : ¬ j.val ≤ p.val := by
          intro h
          apply hjp
          exact Fin.le_iff_val_le_val.mpr h
        apply Fin.ext
        change j.val = p.val + 1
        omega
      subst j
      have hraw' :
          (sign, (⟨q.castSucc, prefixCoefficients ell' q⟩ : PacketLabel m)) ∈
            (childRequestAtNamed C P.request p ell a ε hε).labels := by
        change (sign, (⟨q.castSucc, prefixCoefficients ell' q⟩ : PacketLabel m)) ∈
          P.request.labels ∪ _
        apply Finset.mem_union.mpr
        right
        cases sign <;> simp [hchildLabel]
      exact hlabels hraw'
  · intro j hj
    by_cases hjp : j < p
    · have hparent := (P.member 0).control.retained_joins j hjp
      rw [hmember] at hparent
      exact hretained (Finset.mem_insert_of_mem hparent)
    · have hjp' : j = p := by
        have hjval : j.val < p.val + 1 := by
          change j.val < p.val + 1 at hj
          exact hj
        apply Fin.ext
        omega
      subst j
      rw [hjoins]
      exact Finset.mem_insert_self p _
  · intro j hj
    by_cases hjp : j ≤ p
    · obtain ⟨rs, hrs, hsum⟩ := (P.member 0).control.normalizations j hjp
      refine ⟨rs ++ [childNormalization p a j], ?_, ?_⟩
      · intro r hr
        simp only [List.mem_append, List.mem_singleton] at hr
        rcases hr with hr | hr
        · have hr' : r ∈ (childRequestAt C P.request p ell a ε hε).normalizations := by
            change r ∈ P.request.normalizations ∪ _
            have hmem := (hrs r hr).1
            rw [hmember] at hmem
            exact Finset.mem_union.mpr (Or.inl hmem)
          exact ⟨hnormalizations hr', (hrs r hr).2⟩
        · subst r
          have hr' : childNormalization p a j ∈
              (childRequestAt C P.request p ell a ε hε).normalizations := by
            change childNormalization p a j ∈ P.request.normalizations ∪ _
            apply Finset.mem_union.mpr
            right
            apply Finset.mem_image.mpr
            refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjp⟩, rfl⟩
          exact ⟨hnormalizations hr', rfl⟩
      · intro l
        rw [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          hsum l]
        by_cases hlp : l < p
        · have hlnp : l ≠ p := ne_of_lt hlp
          have hlq : l < (⟨p.val + 1, hp⟩ : Fin m) := by
            change l.val < p.val + 1
            change l.val < p.val at hlp
            omega
          simp [childNormalization, hlp, hlnp, hlq]
        · by_cases hleq : l = p
          · subst l
            have hpq : p < (⟨p.val + 1, hp⟩ : Fin m) := by
              change p.val < p.val + 1
              omega
            simp [childNormalization, hjp, hpq]
          · have hple : p < l := lt_of_le_of_ne (le_of_not_gt hlp) (Ne.symm hleq)
            have hlq : ¬ l < (⟨p.val + 1, hp⟩ : Fin m) := by
              intro hlq
              change l.val < p.val + 1 at hlq
              change p.val < l.val at hple
              omega
            simp [childNormalization, hlp, hleq, hlq]
    · have hjq : j = q := by
        have hjval : j.val ≤ p.val + 1 := by
          change j.val ≤ p.val + 1 at hj
          exact hj
        have hnot : ¬ j.val ≤ p.val := by
          intro h
          apply hjp
          exact Fin.le_iff_val_le_val.mpr h
        apply Fin.ext
        change j.val = p.val + 1
        omega
      subst j
      refine ⟨[], ?_, ?_⟩
      · intro r hr
        simp at hr
      · intro l
        change 0 = if q ≤ l ∧ l < q then ell' l else 0
        by_cases hc : q ≤ l ∧ l < q
        · exact (not_lt_of_ge hc.1 hc.2).elim
        · simp [hc]
  · have hzero : [] ∈ P.request.derivatives := by
      have h := (P.member 0).control.zeroth
      rw [hmember] at h
      exact h
    exact hderivatives hzero
  · intro slot
    have hfirst : [slot] ∈ P.request.derivatives := by
      have h := (P.member 0).control.first slot
      rw [hmember] at h
      exact h
    exact hderivatives hfirst
  · exact (le_max_right _ _).trans htaylor
  · exact P.window.trans hwindow
  · have hlead : RootTargets.leadingSideWeight F ≤
        (childRequestAt C P.request p ell a ε hε).minimumSideWeight := by
      change RootTargets.leadingSideWeight F ≤
        max P.request.minimumSideWeight
          (max (RootTargets.leadingSideWeight F)
            (2 + ∑ j, |Function.update ell p a j|))
      exact (le_max_left _ _).trans (le_max_right _ _)
    exact hlead.trans hweight
  · intro r
    have hrequest :
        2 + (∑ j, |Function.update ell p a j|) ≤ R''.minimumSideWeight := by
      have hchild :
          2 + (∑ j, |Function.update ell p a j|) ≤
            (childRequestAt C P.request p ell a ε hε).minimumSideWeight := by
        change 2 + (∑ j, |Function.update ell p a j|) ≤
          max P.request.minimumSideWeight
            (max (RootTargets.leadingSideWeight F)
              (2 + ∑ j, |Function.update ell p a j|))
        exact (le_max_right _ _).trans (le_max_right _ _)
      exact hchild.trans hweight
    exact hrequest.trans (S'.family.test r).side_weight_guard
  · intro j hj
    have hj' : j ∈ insert p P.request.retainedJoins := by
      rw [← hjoins]
      exact hj
    simp only [Finset.mem_insert] at hj'
    rcases hj' with hjp | hjold
    · change j.val < p.val + 1
      have hval : j.val = p.val := congrArg Fin.val hjp
      omega
    · have hjstate : j ∈ (P.member 0).request.retainedJoins := by
        change j ∈ (D.pathSupply.state (P.member 0).history).request.retainedJoins
        rw [hmember]
        exact hjold
      have hbefore := (P.member 0).no_later_joins j hjstate
      change j.val < p.val + 1
      change j.val < p.val at hbefore
      omega

#print axioms childRequestAtNamed_refines
#print axioms childRequestAtNamed_eq
#print axioms working_child_request_facts_atNamedContours

end Hilbert16.CleanRoom
