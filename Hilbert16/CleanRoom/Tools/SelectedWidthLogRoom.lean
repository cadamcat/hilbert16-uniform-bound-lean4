import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AdjustmentBounds
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LogJetBound
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScaleLogJets
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.PromotionLogScale
import Hilbert16.CleanRoom.Tools.SelectedUnitLogRoom
import Hilbert16.CleanRoom.WidthScale
/-! # The logarithmic width on selected reference power balls

The scale bounds at the selected reference anchors give the same
logarithmic jet loss on the convex fixed-free balls. The regular
unit is controlled on the same balls. All original free coordinates
remain fixed, including in the uniform background jet estimate.
Source: `05-elimination.tex:120–173,383–401,508–526`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Width.Regular

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k f pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I : Endpoint source} {w : StageWidth I} {free : Fin f → Fin I.k} {s : ℕ → ℕ}

set_option maxHeartbeats 6000000 in
/-- The selected reference's full width has controlled logarithmic
first jets on a common power room in its fixed-free slice. -/
theorem selected_log_room (reg : w.Regular I) (calculus : Packages.FormulaPacketClosure source)
    (hs : StrictMono s) (power : 1 ≤ pw) (fixed : ∀ j, I.oldFree j ∈ range free)
    (room : RoomIn (I.anchors.point ∘ s) (w.current I ∘ I.anchors.point ∘ s) pw
      (frozenSlice free (I.anchors.point ∘ s)) I.field.core.realDomain) :
    let q := I.anchors.point ∘ s
    let ρ := w.current I ∘ q
    ∃ c : ℝ, 0 < c ∧
      (∀ᶠ i in atTop, region q ρ pw (frozenSlice free q) c i ⊆ I.field.core.realDomain) ∧
      LogJetBound (region q ρ pw (frozenSlice free q) c) ρ 1 (Real.log ∘ w.current I) ∧
      (∀ᶠ i in atTop, ∀ x ∈ region q ρ pw (frozenSlice free q) c i,
        DifferentiableAt ℝ (Real.log ∘ w.current I) x) := by
  let q := I.anchors.point ∘ s
  let ρ := w.current I ∘ q
  let S := fun c => region q ρ pw (frozenSlice free q) c
  have pos : ∀ᶠ a in atTop, 0 < ρ a := hs.tendsto_atTop.eventually reg.vanishes.1
  have lim : Tendsto ρ atTop (𝓝 0) := reg.vanishes.2.comp hs.tendsto_atTop
  obtain ⟨c,hc,domain⟩ := room
  obtain ⟨c',hc',unitSmooth,unitJets⟩ := reg.selected_unit_log_room calculus hs power ⟨c,hc,domain⟩
  let d := min c c'
  have included : ∀ᶠ a in atTop, S d a ⊆ S c a ∧ S d a ⊆ S c' a := by
    filter_upwards [pos] with a hp
    exact ⟨fun _ h => mem_region_of_le (pow_nonneg hp.le _) (min_le_left _ _) h,
      fun _ h => mem_region_of_le (pow_nonneg hp.le _) (min_le_right _ _) h⟩
  have dom : ∀ᶠ a in atTop, S d a ⊆ I.field.core.realDomain := by
    filter_upwards [included,domain] with a hi hd
    exact hi.1.trans hd
  have balls : ∀ᶠ a in atTop, Convex ℝ (S d a) ∧ q a ∈ S d a ∧ S d a ⊆ ball (q a) (d * ρ a ^ pw) := by
    filter_upwards [pos] with a hp
    refine ⟨(convex_ball _ _).inter (frozenSlice_convex _ _ _),?_,inter_subset_left⟩
    exact ⟨mem_ball_self (mul_pos (lt_min hc hc') (pow_pos hp _)),frozenSlice_anchor _ _ _⟩
  have small : Tendsto (fun a => d * ρ a ^ pw) atTop (𝓝 0) := by
    simpa only [zero_pow (show pw ≠ 0 by omega),mul_zero] using (lim.pow pw).const_mul d
  have bg (j : Fin I.m) (dep : j ∉ range I.F.freeNode) :
      LogJetBound (S d) ρ 1 (fun x => I.field.core.realBackgroundFunction x j) := by
    obtain ⟨c₀,K,hc₀,hK,estimate⟩ := I.history.background_slice_bound calculus.2.2.2 j dep 1
    refine ⟨K,hK.le,0,?_⟩
    filter_upwards [hs.tendsto_atTop.eventually estimate,dom,small.eventually (gt_mem_nhds hc₀)] with a he hd hr x hx l lo hi
    obtain rfl : l=1 := by omega
    rw [pow_zero,mul_one]
    apply he x (hd hx) ((mem_ball.mp hx.1).trans hr)
    intro j
    obtain ⟨l,hl⟩ := fixed j
    exact (congrArg (fun u => x (Fin.natAdd I.n u)) hl.symm).trans
      ((hx.2 l).trans (congrArg (fun u => q a (Fin.natAdd I.n u)) hl))
  obtain ⟨first,K,hfirst,zeros,hK,scales⟩ := reg.logarithmic_scale_bound calculus
  have sizes : ∀ᶠ a in atTop, ∀ j, first ≤ j → I.field.core.realScaleFunction (q a) j ≤ K * (1+|Real.log (ρ a)|) := by
    filter_upwards [hs.tendsto_atTop.eventually scales] with a ha j hj
    change I.field.core.realScaleFunction (I.anchors.point (s a)) j ≤ K * (1+|Real.log (w.current I (I.anchors.point (s a)))|)
    rw [← RealPacketField.scale_eq_real I.field _ (I.anchors.admissible (s a))]
    exact ha j hj
  have each := LogJetBound.scales I.field.core first dom pos lim power le_rfl balls hK.le sizes bg
  let g := fun x : Space (I.n+I.k) => -(∑ j, w.exponent j * I.field.scale x j)
  let h := fun x : Space (I.n+I.k) => ∑ j, (-w.exponent j) * I.field.core.realScaleFunction x j
  have hg : LogJetBound (S d) ρ 1 h := by
    apply LogJetBound.linear
    · filter_upwards [dom] with a hd x hx j
      exact ((LogJetBound.scale_smooth _ _).contDiffAt (I.field.core.realDomain_open.mem_nhds (hd hx))).of_le (by simp)
    · intro j nz
      exact each j (le_of_not_gt fun lt => nz (by rw [zeros j lt,neg_zero]))
  have logJet : LogJetBound (S d) ρ 1 g := by
    apply hg.congr
    filter_upwards [dom] with a hd x hx
    filter_upwards [I.field.core.realDomain_open.mem_nhds (hd hx)] with y hy
    simp only [g,h,RealPacketField.scale_eq_real _ _ hy,neg_mul,Finset.sum_neg_distrib]
  have unitJet : LogJetBound (S d) ρ 1 (Real.log ∘ I.history.value w.unit) := by
    obtain ⟨K,hK,N,ev⟩ := unitJets
    refine ⟨K,hK,N,?_⟩
    filter_upwards [ev,included] with a he hi x hx
    exact he x (hi.2 hx)
  let f := I.history.value w.unit
  have smooth : ∀ᶠ a in atTop, ∀ x ∈ S d a, ContDiffAt ℝ 1 (Real.log ∘ f) x ∧ ContDiffAt ℝ 1 g x := by
    filter_upwards [included,dom,unitSmooth] with a hi hd hu x hx
    have unit := hu x (hi.2 hx)
    refine ⟨unit.2.log unit.1.ne',?_⟩
    have scaleSmooth (j : Fin I.m) : ContDiffAt ℝ 1 (fun y => I.field.scale y j) x := by
      apply (((LogJetBound.scale_smooth I.field.core j).contDiffAt
        (I.field.core.realDomain_open.mem_nhds (hd hx))).of_le (by simp)).congr_of_eventuallyEq
      filter_upwards [I.field.core.realDomain_open.mem_nhds (hd hx)] with y hy
      exact congrFun (RealPacketField.scale_eq_real I.field y hy) j
    exact (ContDiffAt.sum (s := Finset.univ) fun j _ => contDiffAt_const.mul (scaleSmooth j)).neg
  have localEq : ∀ᶠ a in atTop, ∀ x ∈ S d a, (Real.log ∘ w.current I) =ᶠ[𝓝 x] fun y => Real.log (f y) + g y := by
    filter_upwards [included,unitSmooth] with a hi hu x hx
    have unit := hu x (hi.2 hx)
    have pos := unit.2.continuousAt.eventually (lt_mem_nhds unit.1)
    filter_upwards [pos] with y hy
    rw [Function.comp_apply,Width.current_product,RealPacketField.monomial,exponentCoordinates_ofCoordinates,Real.log_mul hy.ne' (Real.exp_pos _).ne',Real.log_exp]
  refine ⟨d,lt_min hc hc',dom,(unitJet.add logJet smooth).congr localEq,?_⟩
  filter_upwards [smooth,localEq] with a hs he x hx
  exact (((hs x hx).1.add (hs x hx).2).differentiableAt one_ne_zero).congr_of_eventuallyEq (he x hx)

#print axioms selected_log_room

end Hilbert16.CleanRoom.Width.Regular
