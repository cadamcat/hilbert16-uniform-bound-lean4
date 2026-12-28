import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.OrdinaryColumns
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.ResidualRestriction
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionScale
import Hilbert16.CleanRoom.StartComparison
/-! # Retaining the initial residual test before the graph solve

The two stages have the same independent coordinates and the
width agrees on the later room. Read the initial test on the
subsequence, using the local equality of the logarithmic derivatives.
Source: `05-elimination.tex:103–175,233–245,254–269`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T Tag Tag' : Type} {m k n M K N d d' l : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X : Endpoint source}
  {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {Z : Fin (d' + 1) → RealPacketField Tag' G N c}
  {B : PacketRegimeWitness (Y 0).core} {B' : PacketRegimeWitness (Z 0).core}
  {H : StageHistory source Y B} {H' : StageHistory source Z B'}
  {p : Promotion l M K} {ret : Retention X H.endpoint}
  {w : StageWidth H.endpoint} {v : StageWidth H'.endpoint} {ξ z : Fin (N + K)}

theorem residual_prefix
    (early : H.endpoint.Earlier H'.endpoint)
    (read : H.endpoint.inputAt H'.endpoint early = id)
    (anchors : H.endpoint.AnchorsKept H'.endpoint early)
    (value : ∀ x ∈ (Z 0).core.realDomain, H'.value v.formula x = H.value w.formula x)
    (chain : ResidualChain p ret H.endpoint w ξ True) (test : LogSensitivity H.endpoint w ξ z 1) :
    ResidualChain p ret H'.endpoint v ξ True ∧ LogSensitivity H'.endpoint v ξ z 1 := by
  let s := H.endpoint.indexAt H'.endpoint early
  have large := (Endpoint.indexAt_strictMono early).tendsto_atTop
  have points : B'.point =ᶠ[atTop] B.point ∘ s := by
    filter_upwards [anchors] with i hi
    rw [read] at hi
    exact hi
  have sub : (Z 0).core.realDomain ⊆ (Y 0).core.realDomain := by
    intro x hx
    have := early.inside x hx
    rw [read] at this
    exact this
  have same (x) (hx : x ∈ (Z 0).core.realDomain) : (Z 0).scale x = (Y 0).scale x := by
    obtain ⟨eq, atInput⟩ := early.current
    funext j
    have e := atInput x hx j
    rw [read] at e
    exact e.symm
  have bg (i : Fin M) (dep : i ∉ range G.freeNode) : EqOn
      (fun x => (Y 0).core.realBackgroundFunction x i)
      (fun x => (Z 0).core.realBackgroundFunction x i) (Z 0).core.realDomain := by
    intro x hx
    refine dependent_background hx (sub hx) dep ?_
    rw [← RealPacketField.scale_eq_real _ _ hx, ← RealPacketField.scale_eq_real _ _ (sub hx), same _ hx]
  have log (x) (hx : x ∈ (Z 0).core.realDomain) :
      fderiv ℝ (Real.log ∘ v.current H'.endpoint) x =
        fderiv ℝ (Real.log ∘ w.current H.endpoint) x := by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [(Z 0).core.realDomain_open.mem_nhds hx] with y hy
    exact congrArg Real.log (value y hy)
  have scales : ∀ᶠ i in atTop, H'.endpoint.field.scale (H'.endpoint.anchors.point i) =
      H.endpoint.field.scale (H.endpoint.anchors.point (s i)) := by
    filter_upwards [points] with i hi
    exact (same _ (B'.admissible i)).trans (congrArg (Y 0).scale hi)
  have widths : ∀ᶠ i in atTop, v.current H'.endpoint (H'.endpoint.anchors.point i) =
      w.current H.endpoint (H.endpoint.anchors.point (s i)) := by
    filter_upwards [points] with i hi
    exact (value _ (B'.admissible i)).trans (congrArg (H.value w.formula) hi)
  have derivatives : ∀ᶠ i in atTop,
      fderiv ℝ (Real.log ∘ v.current H'.endpoint) (H'.endpoint.anchors.point i) =
        fderiv ℝ (Real.log ∘ w.current H.endpoint) (H.endpoint.anchors.point (s i)) := by
    filter_upwards [points] with i hi
    exact (log _ (B'.admissible i)).trans
      (congrArg (fderiv ℝ (Real.log ∘ w.current H.endpoint)) hi)
  constructor
  · obtain ⟨eq, r, node, sole, dep, first, adj, unit, free, ⟨L, pos, growth⟩, lim⟩ := chain
    simp only [Fin.cast_eq_self] at sole growth lim
    refine ⟨rfl, r, node, ?_, dep, first, adj, unit, free, ⟨L, pos, ?_⟩, ?_⟩
    · exact sole.restrict large points (Z 0).core.realDomain_open sub bg
    · filter_upwards [large.eventually growth, scales, widths] with i hi sc wi j
      rw [sc, wi]
      exact hi j
    · refine (lim.comp large).congr' ?_
      filter_upwards [scales, derivatives] with i sc di
      simp only [Function.comp_apply, sc, di, s]
      rfl
  · obtain ⟨lim, L, pos, r, bound⟩ := test
    refine ⟨(lim.comp large).congr' ?_, L, pos, r, ?_⟩
    · filter_upwards [widths, derivatives] with i wi di
      simp only [Function.comp_apply, wi, di, s]
      rfl
    · filter_upwards [large.eventually bound, derivatives, widths] with i hi di wi
      simp only [di, Function.comp_apply, wi]
      exact hi

#print axioms residual_prefix

end Hilbert16.CleanRoom
