import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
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
# Requested controls at the first child

The actual child demand supplies the two raw levels and the root
normalization. Refinement preserves the old derivative words, while the
later extension preserves the safe-column window.
Source: 03-separation.tex:91–112,270–294,1065–1116,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- All finite request clauses for the first child use the actual old
request and its chosen later extension. -/
theorem probe_first_request_controls (C : PacketCore Tag F n b)
    (ν : Hilbert16.Retest.FlagExponent m) (R R' : PacketRequest m n k b)
    (hp : C.firstBand.val + 1 < m) (a ε : ℝ) (hε : 0 < ε)
    (href : (probeChildRequest C (exponentCoordinates m ν) R C.firstBand a ε hε).Refines R')
    (hext : LaterRequestExtension R R')
    (raw : ∀ sign j, j ≤ C.firstBand →
      (sign, ⟨j.castSucc, prefixCoefficients (exponentCoordinates m ν) j⟩) ∈ R.labels)
    (hzero : [] ∈ R.derivatives)
    (hfirst : ∀ slot : ComplexDerivativeSlot (n + k), [slot] ∈ R.derivatives)
    (hwindow : 2 ≤ R.collarWindowConstant) :
    let p : Fin m := ⟨C.firstBand.val + 1, hp⟩
    let ell := Function.update (exponentCoordinates m ν) C.firstBand a
    (∀ sign j, j ≤ p → (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R'.labels) ∧
    (∀ j, j < p → j ∈ R'.retainedJoins) ∧
    (∀ j : Fin m, j ≤ p → ∃ rs : List (NormalizationRequest m),
      (∀ r ∈ rs, r ∈ R'.normalizations ∧ r.band = j) ∧
      ∀ l, (rs.map (fun r => r.exponent l)).sum =
        if j ≤ l ∧ l < p then ell l else 0) ∧
    [] ∈ R'.derivatives ∧
    (∀ slot : ComplexDerivativeSlot (n + k), [slot] ∈ R'.derivatives) ∧
    Hilbert16.RootTargets.leadingSideWeight F ≤ R'.minimumSideWeight ∧
    2 ≤ R'.taylorOrder ∧ 2 ≤ R'.collarWindowConstant := by
  classical
  dsimp only
  refine ⟨probe_child_request_raw_labels C ν R C.firstBand hp a ε hε href raw,
    ?_, ?_, href.2.2.1 hzero, fun slot => href.2.2.1 (hfirst slot), ?_, ?_,
    hwindow.trans hext.2.2.2.2.1⟩
  · intro j hj
    have hjroot : j = C.firstBand := by
      apply Fin.ext
      have hr := C.firstBand_zero
      change j.val < C.firstBand.val + 1 at hj
      omega
    subst j
    exact href.2.1 (Finset.mem_insert_self _ _)
  · intro j hj
    by_cases hinner : j ≤ C.firstBand
    · refine ⟨[probeChildNormalization C.firstBand a j], ?_, ?_⟩
      · intro r hr
        have heq : r = probeChildNormalization C.firstBand a j := by simpa using hr
        subst r
        refine ⟨href.2.2.2.2.2.2.2.1 (Finset.mem_union_right _ ?_), rfl⟩
        exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinner⟩, rfl⟩
      · intro l
        have hlt : l < (⟨C.firstBand.val + 1, hp⟩ : Fin m) ↔ l ≤ C.firstBand := by
          change l.val < C.firstBand.val + 1 ↔ l.val ≤ C.firstBand.val
          omega
        have hle : l ≤ C.firstBand ↔ l = C.firstBand := by
          constructor
          · intro h
            apply Fin.ext
            have hr := C.firstBand_zero
            change l.val ≤ C.firstBand.val at h
            omega
          · rintro rfl
            exact le_rfl
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          probeChildNormalization, hlt, hle]
        by_cases hl : j ≤ l ∧ l = C.firstBand
        · rcases hl with ⟨hjl, rfl⟩
          simp [hjl]
        · simp only [if_neg hl]
    · refine ⟨[], by simp, ?_⟩
      intro l
      have hn : ¬(j ≤ l ∧ l < (⟨C.firstBand.val + 1, hp⟩ : Fin m)) := by
        intro h
        apply hinner
        have h' := h.1
        have h'' := h.2
        change j.val ≤ l.val at h'
        change l.val < C.firstBand.val + 1 at h''
        change j.val ≤ C.firstBand.val
        omega
      simp only [List.map_nil, List.sum_nil, if_neg hn]
  · exact (le_max_left _ _).trans
      ((le_max_right _ _).trans href.2.2.2.2.1)
  · exact (le_max_right _ _).trans href.2.2.2.2.2.2.2.2.2.1

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
