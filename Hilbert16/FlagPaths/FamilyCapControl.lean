import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Restrictions of families with common cap estimates -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint.FamilyCapControl

open Filter Set
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {T : ι → PacketTest F n b R}
  {n' : ℕ} {b' : Space n'} {R' : PacketRequest m n' k b'} {ι' : Type}
  {T' : ι' → PacketTest F n' b' R'}

/-- The real free logarithms and their rates on a retained interval
agree with those of the same complex free path.
Source: 02-flags.tex:288–322,366–385 and 03-separation.tex:78–112. -/
private theorem free_agreement (A : PacketTest F n b R) (B : PacketTest F n' b' R')
    (same : A.path.freeLog = B.path.freeLog) {u : ℝ} (ha : A.workingAnchor - R.backstep < u)
    (hb : B.workingAnchor - R'.backstep < u) {j : Fin m} (free : j ∈ range F.freeNode) :
    A.path.referenceLog j u = B.path.referenceLog j u ∧ A.path.rate j u = B.path.rate j u := by
  obtain ⟨l, rfl⟩ := free
  have eq : A.path.referenceLog (F.freeNode l) =ᶠ[𝓝 u] B.path.referenceLog (F.freeNode l) := by
    filter_upwards [lt_mem_nhds (A.geometry.path_start.trans_lt (A.geometry_backstep.trans_lt ha)),
      lt_mem_nhds (B.geometry.path_start.trans_lt (B.geometry_backstep.trans_lt hb))] with v av bv
    rw [A.path.free_agreement l v av, B.path.free_agreement l v bv, same]
  exact ⟨eq.self_of_nhds, eq.deriv_eq⟩

/-- The comparison on the open tested intervals extends to their left endpoints, since both
sides are continuous in the variable.
Source: 02-flags.tex:305–322,366–385 and 04-calculus.tex:46–57. -/
theorem of_gt
    (h : ∀ d e c : Fin m, e.val = d.val + 1 → e < c → LeadingChild F d c →
      (∀ j, e ≤ j → j ≤ c → j ∈ Set.range F.freeNode) →
      ∀ ε : ℝ, 0 < ε → ∃ U : ℝ, ∀ i u, U ≤ u → (T i).workingAnchor - R.backstep < u →
        (T i).path.referenceLog e u - (T i).path.referenceLog c u ≤
          ε * Real.exp ((T i).path.referenceLog c u) ∧
        (T i).path.rate e u - (T i).path.rate c u ≤
          ε * Real.exp ((T i).path.referenceLog c u) * (T i).path.rate c u) :
    FamilyCapControl T := by
  intro d e c next lt lead free ε pos
  obtain ⟨U, hU⟩ := h d e c next lt lead free ε pos
  refine ⟨U, fun i u hu hs => ?_⟩
  let P := (T i).path
  have cf (l : Fin m) : Continuous (P.referenceLog l) := ContDiff.continuous (P.referenceLog_smooth l)
  have cr (l : Fin m) : Continuous (P.rate l) :=
    ContDiff.continuous_deriv (P.referenceLog_smooth l) (by simp)
  have closed : IsClosed {v : ℝ | P.referenceLog e v - P.referenceLog c v ≤
      ε * Real.exp (P.referenceLog c v) ∧
      P.rate e v - P.rate c v ≤ ε * Real.exp (P.referenceLog c v) * P.rate c v} :=
    (isClosed_le ((cf e).sub (cf c)) (continuous_const.mul (cf c).rexp)).inter
      (isClosed_le ((cr e).sub (cr c)) ((continuous_const.mul (cf c).rexp).mul (cr c)))
  have sub : Ioi u ⊆ {v : ℝ | P.referenceLog e v - P.referenceLog c v ≤
      ε * Real.exp (P.referenceLog c v) ∧
      P.rate e v - P.rate c v ≤ ε * Real.exp (P.referenceLog c v) * P.rate c v} :=
    fun v hv => hU i v (hu.trans (le_of_lt hv)) (hs.trans_lt hv)
  exact closed.closure_subset_iff.mpr sub (by rw [closure_Ioi]; exact Set.mem_Ici.mpr le_rfl)

/-- Reindexing the free paths and shortening their tested intervals
preserves the comparison even if the ordinary variables change.
Source: 02-flags.tex:305–322,470–493 and 03-separation.tex:91–112. -/
theorem reindex (h : FamilyCapControl T) (σ : ι' → ι)
    (same : ∀ i, (T (σ i)).path.freeLog = (T' i).path.freeLog)
    (start : ∀ i, (T (σ i)).workingAnchor - R.backstep ≤ (T' i).workingAnchor - R'.backstep) :
    FamilyCapControl T' := by
  refine of_gt fun d e c next lt lead free ε pos => ?_
  obtain ⟨U, hU⟩ := h d e c next lt lead free ε pos
  refine ⟨U, fun i u hu hs => ?_⟩
  have old := (start i).trans_lt hs
  obtain ⟨ef, er⟩ := free_agreement _ _ (same i) old hs (free e le_rfl lt.le)
  obtain ⟨cf, cr⟩ := free_agreement _ _ (same i) old hs (free c lt.le le_rfl)
  rw [← ef, ← er, ← cf, ← cr]
  exact hU (σ i) u hu old.le

/-- An all-free signature has no dependent predecessor.
Source: 02-flags.tex:305–322,470–487. -/
theorem all_free (tests : ι → PacketTest F n b R)
    (free : ∀ j, j ∈ range F.freeNode) : FamilyCapControl tests := by
  intro d _ _ _ _ lead
  exact (lead.1 (free d)).elim

end Hilbert16.Blueprint.FamilyCapControl
