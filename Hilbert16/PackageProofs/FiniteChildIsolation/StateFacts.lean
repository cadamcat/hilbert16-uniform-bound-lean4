import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.LeadingBuffer
import Hilbert16.PackageProofs.FiniteChildIsolation.Request
import Hilbert16.PackageProofs.FiniteChildIsolation.RequestExtension
/-!
# Requested data on the later state of a child request

The later state of the child request carries every label, join, normalization,
derivative and parameter that the coupling at level `p + 1` reads, and its
retained joins all precede the new level.
Source: 03-separation.tex:91–112, 1065–1111.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}


theorem childState_facts {p : Fin m} {ell : Space m} (G : SelectedCoupledPrefix V p ell) (a ε : ℝ)
    (hε : 0 < ε) (hp : p.val + 1 < m) :
    let S := V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))
    let q : Fin m := ⟨p.val + 1, hp⟩
    let ell' := Function.update ell p a
    (∀ sign (j : Fin m), j ≤ q →
      (sign, ⟨j.castSucc, prefixCoefficients ell' j⟩) ∈ S.request.labels) ∧
    (∀ j, j < q → j ∈ S.request.retainedJoins) ∧
    (∀ j : Fin m, j ≤ q → ∃ rs : List (NormalizationRequest m),
      (∀ r ∈ rs, r ∈ S.request.normalizations ∧ r.band = j) ∧
        ∀ l, (rs.map (fun r => r.exponent l)).sum = if j ≤ l ∧ l < q then ell' l else 0) ∧
    [] ∈ S.request.derivatives ∧
    (∀ slot : ComplexDerivativeSlot (n + k), [slot] ∈ S.request.derivatives) ∧
    (0 < q.val → 2 ≤ S.request.taylorOrder) ∧
    (0 < q.val → 2 ≤ S.request.collarWindowConstant) ∧
    leadingSideWeight F ≤ S.request.minimumSideWeight ∧
    2 + (∑ j, |ell' j|) ≤ (S.family.test ()).geometry.sideWeight ∧
    (∀ j ∈ S.request.retainedJoins, j < q) := by
  classical
  intro S q ell'
  have hext := childRequest_extension G a ε hε
  have hrefines := V.requested G.history (childRequest G a ε hε) hext (childRequest_heldDemandsKept G a ε hε hp)
  have hjoins_eq : S.request.retainedJoins = insert p G.request.retainedJoins :=
    V.extension_joins G.history (childRequest G a ε hε) hext (childRequest_heldDemandsKept G a ε hε hp)
  have hwindow_le : (childRequest G a ε hε).collarWindowConstant ≤
      S.request.collarWindowConstant :=
    V.collar_window G.history (childRequest G a ε hε) hext (childRequest_heldDemandsKept G a ε hε hp)
  rcases hrefines with
    ⟨hlabels_sub, hretained_sub, hderivatives_sub, _, hweight_le, _, _,
      hnormalizations_sub, _, htaylor_le, _, _⟩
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
    symm
    have hcoeff : Fin.snoc (prefixCoefficients ell p) a =
        prefixCoefficients ell' q := by
      funext j
      refine Fin.lastCases ?_ ?_ j
      · rw [Fin.snoc_last]
        change a = Function.update ell p a p
        simp
      · intro i
        rw [Fin.snoc_castSucc]
        have hne : (⟨i.val, lt_trans i.isLt p.isLt⟩ : Fin m) ≠ p := by
          intro heq
          have hv : i.val = p.val := congrArg Fin.val heq
          exact (ne_of_lt i.isLt) hv
        change ell ⟨i.val, lt_trans i.isLt p.isLt⟩ =
          Function.update ell p a ⟨i.val, lt_trans i.isLt p.isLt⟩
        simp only [Function.update_of_ne hne]
    change (⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
      Fin.snoc (prefixCoefficients ell p) a⟩ : PacketLabel m) = _
    rw [hcoeff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro sign j hj
    by_cases hjp : j ≤ p
    · have hraw := G.control.raw_labels sign j hjp
      have hraw' :
          (sign, (⟨j.castSucc, prefixCoefficients ell' j⟩ : PacketLabel m)) ∈
            (childRequest G a ε hε).labels := by
        change (sign, (⟨j.castSucc, prefixCoefficients ell' j⟩ : PacketLabel m)) ∈
          G.request.labels ∪ _
        apply Finset.mem_union.mpr
        left
        simpa [hprefix j hjp] using hraw
      exact hlabels_sub hraw'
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
            (childRequest G a ε hε).labels := by
        change (sign, (⟨q.castSucc, prefixCoefficients ell' q⟩ : PacketLabel m)) ∈
          G.request.labels ∪ _
        apply Finset.mem_union.mpr
        right
        apply Finset.mem_union.mpr
        left
        cases sign <;> simp [hchildLabel]
      exact hlabels_sub hraw'
  · intro j hj
    by_cases hjp : j < p
    · exact hretained_sub (Finset.mem_insert_of_mem (G.control.retained_joins j hjp))
    · have hjp' : j = p := by
        have hjval : j.val < p.val + 1 := by
          change j.val < p.val + 1 at hj
          exact hj
        apply Fin.ext
        omega
      subst j
      rw [hjoins_eq]
      exact Finset.mem_insert_self p _
  · intro j hj
    by_cases hjp : j ≤ p
    · obtain ⟨rs, hrs, hsum⟩ := G.control.normalizations j hjp
      refine ⟨rs ++ [childNormalization p a j], ?_, ?_⟩
      · intro r hr
        simp only [List.mem_append, List.mem_singleton] at hr
        rcases hr with hr | hr
        · have hr' : r ∈ (childRequest G a ε hε).normalizations := by
            change r ∈ G.request.normalizations ∪ _
            exact Finset.mem_union.mpr (Or.inl (hrs r hr).1)
          exact ⟨hnormalizations_sub hr', (hrs r hr).2⟩
        · subst r
          have hr' : childNormalization p a j ∈ (childRequest G a ε hε).normalizations := by
            change childNormalization p a j ∈ G.request.normalizations ∪ _
            apply Finset.mem_union.mpr
            right
            apply Finset.mem_image.mpr
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjp⟩, rfl⟩
          exact ⟨hnormalizations_sub hr', rfl⟩
      · intro l
        rw [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          hsum l]
        by_cases hlp : l < p
        · have hlnp : l ≠ p := ne_of_lt hlp
          have hlq : l < q := by
            change l.val < p.val + 1
            change l.val < p.val at hlp
            omega
          simp [childNormalization, hlp, hlnp, hlq, ell']
        · by_cases hleq : l = p
          · subst l
            have hpq : p < q := by
              change p.val < p.val + 1
              omega
            simp [childNormalization, hjp, hpq, ell']
          · have hple : p < l := lt_of_le_of_ne (le_of_not_gt hlp) (Ne.symm hleq)
            have hlq : ¬ l < q := by
              intro hlq
              change l.val < p.val + 1 at hlq
              change p.val < l.val at hple
              omega
            simp [childNormalization, hlp, hleq, hlq, ell']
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
  · exact hderivatives_sub G.control.zeroth
  · intro slot
    exact hderivatives_sub (G.control.first slot)
  · intro _
    exact (le_max_right G.request.taylorOrder 2).trans htaylor_le
  · intro _
    exact (le_max_right G.request.collarWindowConstant 2).trans hwindow_le
  · have hlead : leadingSideWeight F ≤
        (childRequest G a ε hε).minimumSideWeight := by
      change leadingSideWeight F ≤
        max G.request.minimumSideWeight
          (max (leadingSideWeight F) (2 + ∑ j, |ell' j|))
      exact (le_max_left _ _).trans (le_max_right _ _)
    exact hlead.trans hweight_le
  · have hrequest : 2 + (∑ j, |ell' j|) ≤ S.request.minimumSideWeight := by
      have hchild : 2 + (∑ j, |ell' j|) ≤ (childRequest G a ε hε).minimumSideWeight := by
        change 2 + (∑ j, |ell' j|) ≤
          max G.request.minimumSideWeight
            (max (leadingSideWeight F) (2 + ∑ j, |ell' j|))
        exact (le_max_right _ _).trans (le_max_right _ _)
      exact hchild.trans hweight_le
    exact hrequest.trans (S.family.test ()).side_weight_guard
  · intro j hj
    rw [hjoins_eq] at hj
    simp only [Finset.mem_insert] at hj
    rcases hj with hjp | hjold
    · subst j
      change p.val < p.val + 1
      omega
    · exact lt_trans (G.no_later_joins j hjold) (by
        change p.val < p.val + 1
        omega)

end Hilbert16.PackageProofs.FiniteChildIsolation
