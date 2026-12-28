import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.Matching.AbsoluteZeros
import Hilbert16.Blueprint.Matching.ContextSources
import Hilbert16.Blueprint.Matching.UnboundedRecords.CommonFlagPacketSystem
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
/-! # Returning free variations to the original total zero set -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology
open Elimination

variable {a n m extra : ℕ} {S : OpenSystem a n m} {G : OpenSystem.Generated S extra}
  {sequence : ℕ → Space (a + n + extra)} {T : DivergentTerminalGraph G sequence}

/-- Every anchor lies in the selected neighbourhoods. -/
theorem CommonFlagPacketSystem.anchor_selected (P : CommonFlagPacketSystem T) (q : ℕ) :
    P.anchors.point q ∈ P.selected := by
  rw [P.reference q]
  exact P.reference_selected q

/-- Current exponential normalizations are nonzero, so their positive
sum of squares has exactly the original finite residual zeros. -/
theorem CommonFlagPacketSystem.scalar_zero_iff (P : CommonFlagPacketSystem T)
    {x : Space (P.ordinaryCount + P.freeCount)} (hx : x ∈ P.scalar.core.realDomain)
    (hsel : x ∈ P.selected) :
    P.scalar.value x = 0 ↔ ∀ j, (T.equation j).eval (P.map x) = 0 := by
  rw [P.sum_squares x hx]
  constructor
  · intro h j
    have hs := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ (Finset.univ : Finset (Fin T.equationCount))) =>
        sq_nonneg ((P.normalized j).value x))).mp h j (Finset.mem_univ j)
    have hz : (P.normalized j).value x = 0 := sq_eq_zero_iff.mp hs
    have hn := P.scalar_room j hx
    rw [← P.raw_identity j x (P.raw_room j hn) hsel, P.normalization j x hn, hz, mul_zero]
  · intro h
    apply Finset.sum_eq_zero
    intro j _
    have hn := P.scalar_room j hx
    have hz : (P.normalized j).value x = 0 := by
      have heq : (P.normalized j).monomial (P.exponent j) x *
          (P.normalized j).value x = 0 :=
        (P.normalization j x hn).symm.trans
          ((P.raw_identity j x (P.raw_room j hn) hsel).trans (h j))
      exact (mul_eq_zero.mp heq).resolve_left (Real.exp_ne_zero _)
    simp only [hz, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]

/-- Every selected original total zero remains an actual scalar zero. -/
theorem CommonFlagPacketSystem.anchors_zero (P : CommonFlagPacketSystem T)
    (hzero : ∀ q, sequence q ∈ G.zeros) : ∀ q, P.scalar.value (P.anchors.point q) = 0 := by
  intro q
  apply (P.scalar_zero_iff (P.anchors.admissible q) (P.anchor_selected q)).mpr
  obtain ⟨U, _, hU, heq⟩ := T.zero_germ (P.subsequence q)
  have h := (heq _ hU).mpr ⟨_,
    ⟨hzero (T.subsequence (P.subsequence q)), T.admissible (P.subsequence q)⟩, rfl⟩
  intro j
  rw [P.hit q]
  exact h.2 j

/-- Free variations are chosen inside the pullback of each proposed
isolation neighborhood and each anchor's graph-uniqueness neighborhood,
where that anchor's recovery holds.
The recovered free input then forces a different original total tuple.
Source: 11-counting.tex:911–930. -/
theorem original_nonisolated_of_packet_variation (P : CommonFlagPacketSystem T)
    (hzero : ∀ q, sequence q ∈ G.zeros) (hvariation : PacketFreeVariation P.scalar P.anchors) :
    ∃ q, ¬ IsIsolated G.zeros (sequence q) := by
  obtain ⟨q, hq⟩ := hvariation P.retainedFree
  refine ⟨T.subsequence (P.subsequence q), ?_⟩
  intro hisolated
  obtain ⟨_, W, hW, hanchorW, hiso⟩ := hisolated
  obtain ⟨U, hU, hanchorU, heq⟩ := T.zero_germ (P.subsequence q)
  have ha := P.anchors.admissible q
  have hmap : ContinuousAt P.map (P.anchors.point q) :=
    (P.map_continuous _ (P.scalar_flag.domain ha)).continuousAt
      (Filter.mem_of_superset (P.scalar.core.realDomain_open.mem_nhds ha) P.scalar_flag.domain)
  have hprojection : Continuous
      (fun z : Space ((a + n + extra) + T.added) => fun j : Fin (a + n + extra) =>
        z (Fin.castAdd T.added j)) :=
    continuous_pi (fun _ => continuous_apply _)
  have hatarget : (fun j => P.map (P.anchors.point q) (Fin.castAdd T.added j)) =
      sequence (T.subsequence (P.subsequence q)) := by
    funext j
    rw [P.hit q]
    simp only [Fin.append_left]
  have hnearU : {x | P.map x ∈ U} ∈ 𝓝 (P.anchors.point q) :=
    hmap.eventually (hU.mem_nhds (by simpa only [P.hit q] using hanchorU))
  have hnearW : {x | (fun j => P.map x (Fin.castAdd T.added j)) ∈ W} ∈
      𝓝 (P.anchors.point q) :=
    (hprojection.continuousAt.comp hmap).eventually
      (hW.mem_nhds (by
        change (fun j => P.map (P.anchors.point q) (Fin.castAdd T.added j)) ∈ W
        rw [hatarget]
        exact hanchorW))
  have hsel := P.anchor_selected q
  have hrec : ∀ᶠ x in 𝓝 (P.anchors.point q), x ∈ P.scalar.core.realDomain → x ∈ P.selected →
      P.scalar.value x = 0 → P.recover q (fun j => P.map x (Fin.castAdd T.added j)) =
        x (Fin.natAdd P.ordinaryCount P.retainedFree) := by
    rw [P.reference q]
    exact P.free_recovery q
  obtain ⟨V, hV, hVopen, hanchorV⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hnearU hnearW)
      (P.selected_open.mem_nhds hsel)) hrec)
  obtain ⟨x, hxV, hx, hxzero, hdifferent⟩ := hq V hVopen hanchorV
  have hxu := (hV hxV).1.1.1
  have hxw := (hV hxV).1.1.2
  have hxs := (hV hxV).1.2
  have hxr : x ∈ P.scalar.core.realDomain → x ∈ P.selected → P.scalar.value x = 0 →
      P.recover q (fun j => P.map x (Fin.castAdd T.added j)) =
        x (Fin.natAdd P.ordinaryCount P.retainedFree) := (hV hxV).2
  obtain ⟨y, ⟨hy, _⟩, hylift⟩ := (heq _ hxu).mp
    ⟨P.target_room x hx hxs, (P.scalar_zero_iff hx hxs).mp hxzero⟩
  have hprojectionx : (fun j => P.map x (Fin.castAdd T.added j)) = y := by
    rw [← hylift]
    funext j
    simp only [Fin.append_left]
  have hyeq := hiso y hy (hprojectionx ▸ hxw)
  have hproject_equal : (fun j => P.map x (Fin.castAdd T.added j)) =
      (fun j => P.map (P.anchors.point q) (Fin.castAdd T.added j)) :=
    hprojectionx.trans (hyeq.trans hatarget.symm)
  apply hdifferent
  calc
    _ = P.recover q (fun j => P.map x (Fin.castAdd T.added j)) :=
      (hxr hx hxs hxzero).symm
    _ = P.recover q (fun j => P.map (P.anchors.point q) (Fin.castAdd T.added j)) :=
      congrArg (P.recover q) hproject_equal
    _ = _ := hrec.self_of_nhds ha hsel (P.anchors_zero hzero q)

#print axioms CommonFlagPacketSystem.scalar_zero_iff
#print axioms CommonFlagPacketSystem.anchors_zero
#print axioms original_nonisolated_of_packet_variation

end Hilbert16.Blueprint
