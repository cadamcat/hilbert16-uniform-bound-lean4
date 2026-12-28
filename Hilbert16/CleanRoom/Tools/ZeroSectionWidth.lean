import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionAnchors
import Hilbert16.CleanRoom.SectionInput
import Hilbert16.CleanRoom.Tools.AdmittedZeroSection
import Hilbert16.CleanRoom.Tools.PromotionSectionIndex
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.WidthDerivative
import Hilbert16.CleanRoom.WidthScale
/-! # A regular width at the zero section

The zero section replaces one ordinary input of the anchors by zero. When
that input is below the square of a regular width, the width changes by
less than half its value, because a regular width has a small derivative in
the ordinary inputs at its anchors. A width which changes by less than half
its value keeps its logarithmic comparison with a floor.
Source: `05-elimination.tex:120–135,601–603,870–874,996–1008`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- A positive sequence tending to zero keeps its logarithmic comparison
with a floor when it is changed by at most half its value. -/
theorem ComparableLogs.of_close {f g δ : ℕ → ℝ} (h : ComparableLogs f δ)
    (pos : ∀ᶠ a in atTop, 0 < f a) (lim : Tendsto f atTop (𝓝 0))
    (close : ∀ᶠ a in atTop, |g a - f a| ≤ f a / 2) : ComparableLogs g δ := by
  obtain ⟨c,K,hc,hK,ev⟩ := h
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let L : ℝ := K * (Real.log 2 + 2 * Real.log 2 / c)
  have toBot : Tendsto (fun a => Real.log (f a)) atTop atBot :=
    Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨lim,pos⟩)
  refine ⟨c/2,K+1,by positivity,by positivity,?_⟩
  filter_upwards [ev,pos,close,toBot.eventually (eventually_le_atBot (-L)),
    lim.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with a ⟨low,up⟩ hf hg hlog small
  have gpos : 0 < g a := by
    have := (abs_le.mp hg).1
    linarith
  have gle : g a ≤ 2 * f a := by
    have := (abs_le.mp hg).2
    linarith
  have gge : f a / 2 ≤ g a := by
    have := (abs_le.mp hg).1
    linarith
  have glt : g a < 1 := by linarith
  have logf : Real.log (f a) < 0 := Real.log_neg hf (by linarith)
  have logg : Real.log (g a) < 0 := Real.log_neg gpos glt
  have upper : Real.log (g a) ≤ Real.log 2 + Real.log (f a) := by
    rw [← Real.log_mul two_ne_zero hf.ne']
    exact Real.log_le_log gpos gle
  have lower : Real.log (f a) - Real.log 2 ≤ Real.log (g a) := by
    rw [← Real.log_div hf.ne' two_ne_zero]
    exact Real.log_le_log (by positivity) (by linarith)
  rw [abs_of_neg logf] at low up
  rw [abs_of_neg logg]
  have big : L ≤ K * |Real.log (δ a)| := by linarith
  have hL : Real.log 2 + 2 * Real.log 2 / c ≤ |Real.log (δ a)| :=
    le_of_mul_le_mul_left (show K * (Real.log 2 + 2 * Real.log 2 / c) ≤ K * |Real.log (δ a)| from big) hK
  have q0 : 0 ≤ 2 * Real.log 2 / c := by positivity
  have hq : 2 * Real.log 2 / c ≤ |Real.log (δ a)| := by linarith
  have hc2 : 2 * Real.log 2 ≤ |Real.log (δ a)| * c := (div_le_iff₀ hc).mp hq
  have h2 : Real.log 2 ≤ |Real.log (δ a)| := by linarith
  constructor
  · have e : c / 2 * |Real.log (δ a)| = (|Real.log (δ a)| * c) / 2 := by ring
    rw [e]
    have e' : c * |Real.log (δ a)| = |Real.log (δ a)| * c := by ring
    rw [e'] at low
    linarith
  · have e : (K + 1) * |Real.log (δ a)| = K * |Real.log (δ a)| + |Real.log (δ a)| := by ring
    rw [e]
    linarith

namespace SectionOf

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

set_option maxHeartbeats 2000000 in
/-- At the zero section the anchors of the earlier chart lose one ordinary
input. If that input is below the square of a regular width, the width at
the point with that input set to zero is within half of the width at the
anchor. -/
theorem width_close (calculus : Packages.FormulaPacketClosure source) {K U : Endpoint source}
    (sec : SectionOf K U) {v : StageWidth K} (reg : v.Regular K)
    (small : ∀ᶠ a in atTop, ∀ i : Fin (K.n+K.k), i.val = U.n →
      |K.anchors.point a i| ≤ v.current K (K.anchors.point a) ^ 2) :
    ∀ᶠ a in atTop, |v.current K (K.inputAt U sec.2.2.2.1 (U.anchors.point a)) -
      v.current K (K.anchors.point a)| ≤ v.current K (K.anchors.point a) / 2 := by
  obtain ⟨hn,hk,hd,h,instr⟩ := sec
  show ∀ᶠ a in atTop, |v.current K (K.inputAt U h (U.anchors.point a)) - v.current K (K.anchors.point a)| ≤
    v.current K (K.anchors.point a) / 2
  have idx : K.indexAt U h = id := SectionOf.index_id ⟨hn,hk,hd,h,instr⟩
  obtain ⟨hIn,_,hkk,keep,zero⟩ := Endpoint.restrict_inputAt h instr
  have anchors := Endpoint.restrict_anchors h instr
  have same : ∀ a (i : Fin (K.n+K.k)), i.val ≠ U.n →
      K.inputAt U h (U.anchors.point a) i = K.anchors.point a i := by
    intro a i hi
    rcases lt_or_gt_of_ne hi with lt | gt
    · have e1 := keep (U.anchors.point a) i ⟨i.val,by omega⟩ (Or.inl ⟨lt,rfl⟩)
      have e2 := anchors a i ⟨i.val,by omega⟩ (Or.inl ⟨lt,rfl⟩)
      rw [idx,id_eq] at e2
      exact e1.trans e2.symm
    · have e1 := keep (U.anchors.point a) i ⟨i.val-1,by omega⟩ (Or.inr ⟨gt,by show i.val-1+1 = i.val; omega⟩)
      have e2 := anchors a i ⟨i.val-1,by omega⟩ (Or.inr ⟨gt,by show i.val-1+1 = i.val; omega⟩)
      rw [idx,id_eq] at e2
      exact e1.trans e2.symm
  have atZero : ∀ a (i : Fin (K.n+K.k)), i.val = U.n → K.inputAt U h (U.anchors.point a) i = 0 :=
    fun a i hi => zero _ i hi
  obtain ⟨positive,lim⟩ := reg.vanishes
  have below : ∀ᶠ a in atTop, v.current K (K.anchors.point a) < 1 := lim.eventually (gt_mem_nhds one_pos)
  have tr : Tracks K.anchors.point K.b K.anchors.point id :=
    Tracks.self tendsto_id K.anchors.ordinary_converges
  have inside : ∀ᶠ a in atTop, K.anchors.point a ∈ K.field.core.realDomain :=
    Eventually.of_forall fun a => K.anchors.admissible a
  have free : ∀ᶠ a in atTop, K.inputAt U h (U.anchors.point a) ∈ frozenSlice id K.anchors.point a := by
    refine Eventually.of_forall fun a => ?_
    show ∀ j, _ = _
    intro j
    exact same a _ (by simp only [Fin.val_natAdd]; omega)
  have coordinate (i : Fin (K.n+K.k)) (hi : i.val = U.n) :
      Tendsto (fun a => K.anchors.point a i) atTop (𝓝 0) := by
    have sq : Tendsto (fun a => v.current K (K.anchors.point a) ^ 2) atTop (𝓝 0) := by
      have := lim.pow 2
      rw [zero_pow two_ne_zero] at this
      exact this
    apply squeeze_zero_norm' _ sq
    filter_upwards [small] with a ha
    rw [Real.norm_eq_abs]
    exact ha i hi
  have near : Tendsto (fun a => K.inputAt U h (U.anchors.point a) - K.anchors.point a) atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    by_cases hi : i.val = U.n
    · have neg := (coordinate i hi).neg
      rw [neg_zero] at neg
      refine neg.congr fun a => ?_
      rw [Pi.sub_apply,atZero a i hi,zero_sub]
    · refine tendsto_const_nhds.congr fun a => ?_
      rw [Pi.sub_apply,same a i hi,sub_self]
      rfl
  have hU : U.n < K.n + K.k := by omega
  have bound := reg.derivative_segment calculus one_pos tr inside free near (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [bound,small,positive,below] with a hb hs hpos hlt
  have lip := hb.2.2
  have dxy : dist (K.inputAt U h (U.anchors.point a)) (K.anchors.point a) ≤
      |K.anchors.point a ⟨U.n,hU⟩| := by
    apply (dist_pi_le_iff (abs_nonneg _)).mpr
    intro i
    by_cases hi : i.val = U.n
    · have e : i = ⟨U.n,hU⟩ := Fin.ext hi
      rw [e,atZero a _ rfl,Real.dist_eq,zero_sub,abs_neg]
    · rw [same a i hi,dist_self]
      exact abs_nonneg _
  simp only [pow_one,Real.dist_eq] at lip
  have sq : |K.anchors.point a ⟨U.n,hU⟩| ≤ v.current K (K.anchors.point a) ^ 2 := hs _ rfl
  have step : v.current K (K.anchors.point a) ^ 2 ≤ v.current K (K.anchors.point a) := by
    nlinarith
  linarith

/-- The width read at the zero section keeps the logarithmic comparison of
the width at the anchors of the chart before the section. -/
theorem comparable (calculus : Packages.FormulaPacketClosure source) {K U : Endpoint source}
    (sec : SectionOf K U) {v : StageWidth K} (reg : v.Regular K) {u : StageWidth U}
    (eq : EqOn (u.current U) (v.current K ∘ K.inputAt U sec.2.2.2.1) U.field.core.realDomain)
    (small : ∀ᶠ a in atTop, ∀ i : Fin (K.n+K.k), i.val = U.n →
      |K.anchors.point a i| ≤ v.current K (K.anchors.point a) ^ 2)
    {σ : ℕ → ℝ} (comparable : ComparableLogs (v.current K ∘ K.anchors.point) σ) :
    ComparableLogs (u.current U ∘ U.anchors.point) σ := by
  obtain ⟨positive,lim⟩ := reg.vanishes
  apply comparable.of_close positive lim
  filter_upwards [sec.width_close calculus reg small] with a ha
  have here := eq (U.anchors.admissible a)
  simp only [Function.comp_apply] at here ⊢
  rw [here]
  exact ha

/-- The power room of a regular width passes to the zero section, with the
width read at the section as radius, when the removed input of the anchors
is below the next power of the width. -/
theorem width_room (calculus : Packages.FormulaPacketClosure source) {K U : Endpoint source}
    (sec : SectionOf K U) {v : StageWidth K} (reg : v.Regular K) {u : StageWidth U}
    (eq : EqOn (u.current U) (v.current K ∘ K.inputAt U sec.2.2.2.1) U.field.core.realDomain)
    {k₀ : ℕ} (free : Fin k₀ → Fin K.k) (free' : Fin k₀ → Fin U.k) (hfree : ∀ i, (free' i).val = (free i).val)
    {pw : ℕ} (hpw : 1 ≤ pw)
    (room : RoomIn K.anchors.point (v.current K ∘ K.anchors.point) pw
      (frozenSlice free K.anchors.point) K.field.core.realDomain)
    (small : ∀ᶠ a in atTop, ∀ i : Fin (K.n+K.k), i.val = U.n →
      |K.anchors.point a i| ≤ v.current K (K.anchors.point a) ^ (pw+1)) :
    RoomIn U.anchors.point (u.current U ∘ U.anchors.point) pw
      (frozenSlice free' U.anchors.point) U.field.core.realDomain := by
  obtain ⟨positive,lim⟩ := reg.vanishes
  have below : ∀ᶠ a in atTop, v.current K (K.anchors.point a) ≤ 1 :=
    lim.eventually (ge_mem_nhds one_pos)
  have square : ∀ᶠ a in atTop, ∀ i : Fin (K.n+K.k), i.val = U.n →
      |K.anchors.point a i| ≤ v.current K (K.anchors.point a) ^ 2 := by
    filter_upwards [small,positive,below] with a ha hp h1 i hi
    exact (ha i hi).trans (pow_le_pow_of_le_one hp.le h1 (by omega))
  have atSection := sec.room free free' hfree room positive lim small
  apply atSection.of_le_radius two_pos
  filter_upwards [sec.width_close calculus reg square,positive] with a ha hp
  have here := eq (U.anchors.admissible a)
  simp only [Function.comp_apply] at here ⊢
  rw [here]
  constructor
  · linarith [(abs_le.mp ha).1]
  · linarith [(abs_le.mp ha).2]

end SectionOf

#print axioms ComparableLogs.of_close
#print axioms SectionOf.width_close
#print axioms SectionOf.comparable
#print axioms SectionOf.width_room

end Hilbert16.CleanRoom
