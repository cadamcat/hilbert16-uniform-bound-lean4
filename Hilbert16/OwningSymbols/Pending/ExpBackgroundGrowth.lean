import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.BackgroundBound
import Hilbert16.ExponentialMonomial.ExpLinear
import Hilbert16.ExponentialMonomial.JetBoundDef
import Hilbert16.ExponentialMonomial.Pending.JetBoundExp
import Hilbert16.ExponentialMonomial.TaylorRoomPoint
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.BandApprox
import Hilbert16.OwningSymbols.ExpBackgroundDefs
import Hilbert16.OwningSymbols.ExpBackgroundEval
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.WordBoundShape
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OutputEstimates
/-!
# Growth of the background exponential

Source: 03-separation.tex:23–34,93–103; 04-calculus.tex:288–304.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section

variable (C : PacketCore Tag F n b) (D : PacketData C) (p : Fin m) (hp : p.val + 1 < m)
  (hp0 : 0 < p.val) (l : Fin m) (next : CoefTail C D (nextBand p hp) 0)
  (control : ExpBackgroundProductControl C D p hp l next)

/-- Logarithmic size paid by words of length at most `N` once background jets grow at rate `|K|`. -/
private def expBackgroundGrowthConst (N : ℕ) (K : ℝ) : ℝ :=
  Real.log (N.factorial : ℝ) + (N : ℝ) * |K| + 1

private theorem expBackgroundGrowthConst_nonneg (N : ℕ) (K : ℝ) :
    0 ≤ expBackgroundGrowthConst N K := by
  unfold expBackgroundGrowthConst
  have hfact : (1 : ℝ) ≤ N.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hlog : 0 ≤ Real.log (N.factorial : ℝ) := Real.log_nonneg hfact
  have hmul : 0 ≤ (N : ℝ) * |K| := mul_nonneg (Nat.cast_nonneg N) (abs_nonneg K)
  linarith [hlog, hmul]

private theorem logPlusNorm_le_factorial_exp {N : ℕ} {B : ℝ} {z : ℂ}
    (hB : 0 ≤ B) (hz : ‖z‖ ≤ (N.factorial : ℝ) * Real.exp B) :
    logPlusNorm z ≤ Real.log (N.factorial : ℝ) + B := by
  have hfact : (1 : ℝ) ≤ N.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hpos : 0 < (N.factorial : ℝ) := by positivity
  have hexp : 0 < Real.exp B := Real.exp_pos _
  have hC : (1 : ℝ) ≤ (N.factorial : ℝ) * Real.exp B :=
    one_le_mul_of_one_le_of_one_le hfact (Real.one_le_exp hB)
  unfold logPlusNorm
  have hmax : max 1 ‖z‖ ≤ (N.factorial : ℝ) * Real.exp B := max_le hC hz
  calc Real.log (max 1 ‖z‖)
      ≤ Real.log ((N.factorial : ℝ) * Real.exp B) :=
        Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax
    _ = Real.log (N.factorial : ℝ) + B := by
        rw [Real.log_mul (ne_of_gt hpos) (ne_of_gt hexp), Real.log_exp]

/-- Past the stated reference-logarithm floor, the band scale is at least one and
dominates this background. -/
private theorem expBackground_background_le_scale {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (a : ι) (sign : Bool) (j : Fin m) {z : ℂ}
    (hz : z ∈ ((A.test a).geometry.room sign j).belowSide)
    (hlog : 5040 * A.commonBound + A.commonBound ^ 2 +
        ((W.taylorOrder + 2 : ℝ) * A.commonBound) + 1 ≤
      (A.test a).path.referenceLog j z.re) :
    1 ≤ (((A.test a).geometry.determination sign j).scale j z).re ∧
      ‖((A.test a).geometry.determination sign j).background z l‖ ≤
        (((A.test a).geometry.determination sign j).scale j z).re := by
  have hc := A.geometry_bound a
  have hc0 := A.commonBound_positive
  set ρ := (A.test a).path.referenceLog j z.re
  set Y := (((A.test a).geometry.determination sign j).scale j z).re
  have hρ5040 : 5040 * A.commonBound ≤ ρ := by nlinarith [sq_nonneg A.commonBound]
  have hρsq : A.commonBound ^ 2 ≤ ρ := by nlinarith [hc0]
  have horder : (W.taylorOrder + 2 : ℝ) * A.commonBound ≤ ρ := by
    nlinarith [sq_nonneg A.commonBound]
  have hre := belowSide_reference_le_scale (A.test a).geometry hz hc hρ5040
  have him := room_im_le_one (A.test a).geometry hz.1 hc hρsq
  have hb := norm_band_background_le A a sign j l hz.1 him
  have h1 : (1 : ℝ) ≤ ρ := by nlinarith [hc0, sq_nonneg A.commonBound]
  exact ⟨h1.trans hre, hb.trans (horder.trans hre)⟩

/-- Logarithmic size of one jet of `exp ∘ b` from a jet bound on `b` and `‖b‖ ≤ Y`. -/
private theorem expBackground_point_logPlusNorm_le {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) (sign : Bool) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign p).domain)
    (word : List (ComplexDerivativeSlot (n + k))) {N : ℕ} (hw : word.length ≤ N)
    {K Y hexc : ℝ} (hY1 : 1 ≤ Y) (hexc0 : 0 ≤ hexc)
    (hjets : ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ N →
      logPlusNorm ((E.backgroundRaw l sign ⟨p.castSucc, 0⟩).jet v z) ≤ |K| * Y + |K| * hexc)
    (hval : ‖(T.geometry.determination sign p).background z l‖ ≤ Y) :
    logPlusNorm (complexIndependentJet word
        (repValue (liftedExp (C.background sign p l)) (E.lift sign p) (T.input z))
        (T.input z)) ≤
      expBackgroundGrowthConst N K * Y + expBackgroundGrowthConst N K * hexc := by
  classical
  let g := C.background sign p l
  obtain ⟨_W, r, _hW, hzW, htag, hloc⟩ := (E.background sign p l).locally_represented z hz
  have hx : T.input z ∈ g.domain r := (hloc z ⟨hzW, hz⟩).1
  have htag' : g.tag r = E.lift sign p := htag.trans (E.background_lift sign p l)
  have hne : Nonempty (RepresentativeAt (liftedExp g) (E.lift sign p) (T.input z)) :=
    ⟨⟨r, hx, htag'⟩⟩
  set s := hne.some
  have hrep : repValue (liftedExp g) (E.lift sign p) (T.input z) =
      fun y => Complex.exp (g.value s.representative y) := by
    funext y
    unfold repValue
    rw [dif_pos hne]
    rfl
  have hjet : complexIndependentJet word
        (repValue (liftedExp g) (E.lift sign p) (T.input z)) (T.input z) =
      complexIndependentJet word (fun y => Complex.exp (g.value s.representative y))
        (T.input z) := by
    rw [hrep]
  rw [hjet]
  set Gbg : ℝ := |K| * Y + |K| * hexc with hGbgEq
  have hGbg0 : 0 ≤ Gbg := by rw [hGbgEq]; positivity
  have hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (g.value s.representative) (g.domain s.representative) :=
    g.smooth s.representative
  have hxS : T.input z ∈ g.domain s.representative := s.contains
  have htagS : g.tag s.representative = (E.background sign p l).lift := by
    rw [E.background_lift sign p l]
    exact s.same_lift
  have hJB : JetBound (g.value s.representative) (T.input z) N (Real.exp Gbg) := by
    intro v hv
    have hraw : logPlusNorm ((E.backgroundRaw l sign ⟨p.castSucc, 0⟩).jet v z) ≤ Gbg := hjets v hv
    have heq : complexIndependentJet v (g.value s.representative) (T.input z) =
        (E.backgroundRaw l sign ⟨p.castSucc, 0⟩).jet v z :=
      (liftedEvaluation_jet_eq_rep (E.background sign p l) hz s.representative htagS hxS v).symm.trans
        (E.background_zero_value l sign p v z hz).symm
    rw [heq]
    exact norm_le_exp_of_logPlusNorm hraw
  have hExp := jetBound_exp (g.domain_open s.representative) hSmooth hxS
    (Real.one_le_exp hGbg0) hJB word hw
  have hval' : ‖g.value s.representative (T.input z)‖ ≤ Y := by
    have heq := liftedEvaluation_jet_eq_rep (E.background sign p l) hz s.representative htagS hxS []
    have hfun : g.value s.representative (T.input z) =
        (E.background sign p l).jet [] z := by
      simpa [complexIndependentJet, g] using heq.symm
    rw [hfun, E.background_identity sign p l z hz]
    exact hval
  have hexp : ‖Complex.exp (g.value s.representative (T.input z))‖ ≤ Real.exp Y := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr
      ((le_trans (le_abs_self _) (Complex.abs_re_le_norm _)).trans hval')
  have hnorm : ‖complexIndependentJet word (fun y => Complex.exp (g.value s.representative y))
      (T.input z)‖ ≤ (N.factorial : ℝ) * Real.exp ((N : ℝ) * Gbg + Y) := by
    have hpow : (Real.exp Gbg) ^ N = Real.exp ((N : ℝ) * Gbg) :=
      (Real.exp_nat_mul Gbg N).symm
    calc
      ‖complexIndependentJet word (fun y => Complex.exp (g.value s.representative y))
          (T.input z)‖
        ≤ (N.factorial : ℝ) * (Real.exp Gbg) ^ N *
            ‖Complex.exp (g.value s.representative (T.input z))‖ := hExp
      _ = (N.factorial : ℝ) * Real.exp ((N : ℝ) * Gbg) *
            ‖Complex.exp (g.value s.representative (T.input z))‖ := by rw [hpow]
      _ ≤ (N.factorial : ℝ) * Real.exp ((N : ℝ) * Gbg) * Real.exp Y :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (N.factorial : ℝ) * (Real.exp ((N : ℝ) * Gbg) * Real.exp Y) := by rw [mul_assoc]
      _ = (N.factorial : ℝ) * Real.exp ((N : ℝ) * Gbg + Y) := by rw [← Real.exp_add]
  have hB : 0 ≤ (N : ℝ) * Gbg + Y := by
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith [hGbg0, hY1, hN]
  have hlog := logPlusNorm_le_factorial_exp hB hnorm
  refine hlog.trans ?_
  have hfact : (1 : ℝ) ≤ N.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hlog0 : 0 ≤ Real.log (N.factorial : ℝ) := Real.log_nonneg hfact
  rw [hGbgEq]
  unfold expBackgroundGrowthConst
  set L0 : ℝ := Real.log (N.factorial : ℝ)
  have hnonneg : 0 ≤ L0 * (Y - 1) + (L0 + 1) * hexc := by
    have hY : 0 ≤ Y - 1 := sub_nonneg.mpr hY1
    exact add_nonneg (mul_nonneg hlog0 hY) (mul_nonneg (add_nonneg hlog0 zero_le_one) hexc0)
  have hEq : L0 + ((N : ℝ) * (|K| * Y + |K| * hexc) + Y) + (L0 * (Y - 1) + (L0 + 1) * hexc) =
      (L0 + (N : ℝ) * |K| + 1) * Y + (L0 + (N : ℝ) * |K| + 1) * hexc := by ring
  linarith [hnonneg, hEq]

/- Proof sketch. As `symbolGrowth_exists` (SymbolEstimates.lean): the only labels of the band
part with nonzero jets are the roots (`expBackgroundEval_spec`); the jets of `exp ∘ b` are
`e^b` times polynomials in the jets of `b` (Faà di Bruno, `TaylorValueAlgebra`-type bounds),
the background is bounded on the band room past a family threshold
(`ExponentialMonomial.norm_band_background_le`), and the background jets have logarithmic
size at most the request growth `K` times the scale (`PacketLabelGrowth` of the background
uses of `symbolDemand`), so the growth constant is a fixed function of `wordBound L` and `K`. -/
/-- Request-level growth of the background exponential on its band part.
Source: 03-separation.tex:23–34,93–103; 04-calculus.tex:288–304. -/
theorem expBackgroundGrowth_exists :
    ∃ growth : PacketRequest m n k b → ℝ → ℝ,
      (∀ (L : PacketRequest m n k b) (W K : ℝ), growth (L.raiseSideWeight W) K = growth L K) ∧
      (∀ L L' : PacketRequest m n k b, L.SameGrowthShape L' → ∀ K, growth L K = growth L' K) ∧
      ∀ (BA : BandAtlas (expBackgroundBandData C D p hp hp0 l next control)) (R : PacketRequest m n k b)
        (hR : PrefixTailRequest p 0 R) (W : PacketRequest m n k b)
        (hW : (symbolDemand C p hp R).Refines W)
        (ι : Type) (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
        (L : PacketRequest m n k b) (hL : PrefixTailRequest p 0 L) (K : ℝ),
        L.GrowthExtension R → PacketLabelGrowth A E (symbolDemand C p hp L) K →
          TailLabelGrowth L (bandPart p 0 R) BA.atlas A
            (fun a => expBackgroundEval C D p hp hp0 l next control BA R hR W hW (A.test a) (E a)) (growth L K) := by
  refine ⟨fun L K => expBackgroundGrowthConst (wordBound L) K, fun _ _ _ => rfl,
    fun L L' h K => by simp only [wordBound_sameShape h], ?_⟩
  intro BA R hR W hW ι A E L hL K hLR hK
  have back : R.backstep ≤ W.backstep := hW.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨H₀, hH₀, hg⟩ := hK
  have hreq : ∀ sign, RequestedBackgroundLabel (symbolDemand C p hp L) sign p 0 l :=
    fun sign => ⟨_, symbolRootBackground C p hp L sign l, rfl, rfl, rfl, Or.inl rfl⟩
  have hzero : logPlusNorm (0 : ℂ) = 0 := by
    unfold logPlusNorm
    simp
  set start : ℝ := 5040 * A.commonBound + A.commonBound ^ 2 +
    ((W.taylorOrder + 2 : ℝ) * A.commonBound) + 1
  refine ⟨⟨H₀.comparisons ++ (List.finRange m).map fun j => (RateExpression.logarithm j, start)⟩,
    ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hH₀ e he
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
      obtain ⟨t, ht, hte⟩ := A.logarithm_comparisons j
      exact ⟨t, ht, hte.symm⟩
  · intro a sign j α word hw z point
    have hz := (A.test a).ownerRegion_onTail_subset
      (expBackgroundEval C D p hp hp0 l next control BA R hR W hW (A.test a) (E a)).room
      sign j .band point.1.1
    have hr := point.1.2.2
    have hr₀ : H₀.Ready (A.test a).path z.re := fun e he => hr e (List.mem_append_left _ he)
    have hlog : start ≤ (A.test a).path.referenceLog j z.re :=
      hr _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))
    have hgeom := expBackground_background_le_scale l A a sign j hz hlog
    set Y := (((A.test a).geometry.determination sign j).scale j z).re
    set e := (A.test a).path.enteringExceptional j
    have he0 : 0 ≤ e := (A.test a).path.enteringExceptional_nonnegative j
    have spec := expBackgroundEval_spec C D p hp hp0 l next control BA R hR W hW (A.test a) (E a)
    by_cases hlab : (⟨j.castSucc, α⟩ : PacketLabel m) = ⟨p.castSucc, 0⟩
    · have hj : j = p := Fin.castSucc_injective _ (congrArg Sigma.fst hlab)
      subst hj
      rw [hlab, spec.2.1 sign word z (BandRoom.belowSide_subset_domain _ hz)]
      exact expBackground_point_logPlusNorm_le C j l (E a) sign
        (BandRoom.belowSide_subset_domain _ hz) word
        (Finset.le_sup (f := List.length) hw) hgeom.1 he0
        (fun v hv => by
          have hvmem : v ∈ (symbolDemand C j hp L).derivatives :=
            mem_jetWords.mpr (hv.trans (Nat.le_succ _))
          have hgrow := hg.background_raw_growth a sign j (0 : Space j.val) l (hreq sign) v
            hvmem z hz ⟨(sub_le_sub_left back _).trans point.1.2.1, hr₀⟩ (symbolRootBackground_used C j hp L (A.test a) sign l hz)
          have hKY : K * Y ≤ |K| * Y :=
            mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith)
          have hKe : K * e ≤ |K| * e :=
            mul_le_mul_of_nonneg_right (le_abs_self K) he0
          linarith)
        hgeom.2
    · rw [spec.2.2 sign _ hlab word z, hzero]
      have hG := expBackgroundGrowthConst_nonneg (wordBound L) K
      exact add_nonneg (mul_nonneg hG (zero_le_one.trans hgeom.1)) (mul_nonneg hG he0)
  · intro a sign j α word hw z point _used
    have hz := (A.test a).ownerRegion_onTail_subset
      (expBackgroundEval C D p hp hp0 l next control BA R hR W hW (A.test a) (E a)).room
      sign j .fringe point.1
    have hr := point.2.2
    have hzbelow := BandRoom.fringe_subset_belowSide _ hz
    have hr₀ : H₀.Ready (A.test a).path z.re := fun e he => hr e (List.mem_append_left _ he)
    have hlog : start ≤ (A.test a).path.referenceLog j z.re :=
      hr _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))
    have hgeom := expBackground_background_le_scale l A a sign j hzbelow hlog
    set Y := (((A.test a).geometry.determination sign j).scale j z).re
    have spec := expBackgroundEval_spec C D p hp hp0 l next control BA R hR W hW (A.test a) (E a)
    by_cases hlab : (⟨j.castSucc, α⟩ : PacketLabel m) = ⟨p.castSucc, 0⟩
    · have hj : j = p := Fin.castSucc_injective _ (congrArg Sigma.fst hlab)
      subst hj
      rw [hlab, spec.2.1 sign word z (BandRoom.belowSide_subset_domain _ hzbelow)]
      refine (expBackground_point_logPlusNorm_le C j l (E a) sign
        (BandRoom.belowSide_subset_domain _ hzbelow) word
        (Finset.le_sup (f := List.length) hw) hgeom.1 le_rfl
        (fun v hv => by
          have hvmem : v ∈ (symbolDemand C j hp L).derivatives :=
            mem_jetWords.mpr (hv.trans (Nat.le_succ _))
          have hside := hg.background_raw_side a sign j (0 : Space j.val) l (hreq sign) v
            hvmem z hz ⟨(sub_le_sub_left back _).trans point.2.1, hr₀⟩ (symbolRootBackground_used C j hp L (A.test a) sign l hzbelow)
          have hKY : K * Y ≤ |K| * Y :=
            mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith)
          linarith)
        hgeom.2).trans_eq ?_
      rw [mul_zero, add_zero]
      unfold wordBound
      rfl
    · rw [spec.2.2 sign _ hlab word z, hzero]
      exact mul_nonneg (expBackgroundGrowthConst_nonneg (wordBound L) K)
        (zero_le_one.trans hgeom.1)

end

end Hilbert16.OwningSymbols
