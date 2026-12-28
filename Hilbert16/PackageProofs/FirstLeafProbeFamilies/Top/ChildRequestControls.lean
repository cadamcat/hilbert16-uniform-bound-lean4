import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildPieceRequest
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildRequest
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RootTargets.RootRequest
/-!
# Finite request controls after an inner join

An old normalization list and the new current-level multiplier combine
into the exact next-prefix normalization. Existing raw labels, selected
joins and derivative words survive the same finite child request.
Source: 03-separation.tex:91–112,1065–1116,1288–1299.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

/-- The new request supplies every original finite control clause for the
next coupling, using the old control's literal normalization lists. -/
theorem probe_child_request_controls (ν : Hilbert16.Retest.FlagExponent m)
    (p : Fin m) (hp : p.val + 1 < m) (positive : 0 < p.val)
    (G : CoupledFamily A E p (exponentCoordinates m ν)) (Q : CoupledQuantitativeControl G)
    (a ε : ℝ) (hε : 0 < ε) {R' : PacketRequest m n k b}
    (href : (probeChildRequest C (exponentCoordinates m ν) R p a ε hε).Refines R')
    (hext : LaterRequestExtension R R') :
    let next : Fin m := ⟨p.val + 1, hp⟩
    let ell := Function.update (exponentCoordinates m ν) p a
    (∀ sign j, j ≤ next → (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R'.labels) ∧
    (∀ j, j < next → j ∈ R'.retainedJoins) ∧
    (∀ j : Fin m, j ≤ next → ∃ rs : List (NormalizationRequest m),
      (∀ r ∈ rs, r ∈ R'.normalizations ∧ r.band = j) ∧
      ∀ l, (rs.map (fun r => r.exponent l)).sum =
        if j ≤ l ∧ l < next then ell l else 0) ∧
    [] ∈ R'.derivatives ∧
    (∀ slot : ComplexDerivativeSlot (n + k), [slot] ∈ R'.derivatives) ∧
    Hilbert16.RootTargets.leadingSideWeight F ≤ R'.minimumSideWeight ∧
    2 ≤ R'.taylorOrder ∧ 2 ≤ R'.collarWindowConstant := by
  classical
  dsimp only
  refine ⟨probe_child_request_raw_labels C ν R p hp a ε hε href Q.raw_labels,
    ?_, ?_, href.2.2.1 Q.zeroth, fun slot => href.2.2.1 (Q.first slot), ?_, ?_,
    (Q.collar_window positive).trans hext.2.2.2.2.1⟩
  · intro j hj
    have hjp : j ≤ p := by change j.val ≤ p.val; change j.val < p.val + 1 at hj; omega
    rcases lt_or_eq_of_le hjp with hjp | rfl
    · exact href.2.1 (Finset.mem_insert_of_mem (Q.retained_joins j hjp))
    · exact href.2.1 (Finset.mem_insert_self _ _)
  · intro j hj
    by_cases hjp : j ≤ p
    · obtain ⟨rs, hmem, hsum⟩ := Q.normalizations j hjp
      refine ⟨rs ++ [probeChildNormalization p a j], ?_, ?_⟩
      · intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact ⟨href.2.2.2.2.2.2.2.1 (Finset.mem_union_left _ (hmem r hr).1), (hmem r hr).2⟩
        · have heq : r = probeChildNormalization p a j := by simpa using hr
          subst r
          refine ⟨href.2.2.2.2.2.2.2.1 (Finset.mem_union_right _ ?_), rfl⟩
          exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjp⟩, rfl⟩
      · intro l
        simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, hsum l]
        by_cases hlt : l < p
        · have hne : l ≠ p := ne_of_lt hlt
          have hnext : l < (⟨p.val + 1, hp⟩ : Fin m) := by change l.val < p.val + 1; omega
          simp [probeChildNormalization, hlt, hne, hnext, Function.update_of_ne hne]
        · by_cases heq : l = p
          · subst l
            have hnext : p < (⟨p.val + 1, hp⟩ : Fin m) := by change p.val < p.val + 1; omega
            simp [probeChildNormalization, hjp, hnext]
          · have hn : ¬l < (⟨p.val + 1, hp⟩ : Fin m) := by
              change ¬l.val < p.val + 1
              change ¬l.val < p.val at hlt
              have hne : l.val ≠ p.val := fun h => heq (Fin.ext h)
              omega
            simp [probeChildNormalization, hlt, heq, hn]
    · refine ⟨[], by simp, ?_⟩
      intro l
      have hn : ¬(j ≤ l ∧ l < (⟨p.val + 1, hp⟩ : Fin m)) := by
        intro h
        apply hjp
        have h1 := h.1
        have h2 := h.2
        change j.val ≤ l.val at h1
        change l.val < p.val + 1 at h2
        change j.val ≤ p.val
        omega
      simp only [List.map_nil, List.sum_nil, if_neg hn]
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans href.2.2.2.2.1)
  · exact (le_max_right _ _).trans href.2.2.2.2.2.2.2.2.2.1

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
