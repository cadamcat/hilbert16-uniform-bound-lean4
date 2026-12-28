import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.BackgroundBound
import Hilbert16.ExponentialMonomial.ExpLinear
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorRoomPoint
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.BandApprox
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.OwningSymbols.ExpBackgroundDefs
import Hilbert16.OwningSymbols.ExpBackgroundEval
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.ExpBackgroundGrowth
import Hilbert16.OwningSymbols.Pending.ExpBackgroundSources
import Hilbert16.OwningSymbols.Pending.WordBoundShape
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.BelowSideScale
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.Separation.CollarDefects
/-!
# Label bounds of the background exponential

Source: 03-separation.tex:91–205; 04-calculus.tex:101–127,403–489.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section

variable (C : PacketCore Tag F n b) (D : PacketData C) (p : Fin m) (hp : p.val + 1 < m)
  (hp0 : 0 < p.val) (l : Fin m) (next : CoefTail C D (nextBand p hp) 0)
  (control : ExpBackgroundProductControl C D p hp l next)

/- Proof sketch. As `symbolLabelBounds_exists` (SymbolEstimates.lean), with the sources given by
`hsrc` (the statement of `expBackgroundSources_exists`; do not use that lemma itself), the growth and side growth from the bounded background and the
background jet growth (as in `expBackgroundGrowth_exists`), safe columns from those of the
background uses, losses and join losses from the loss control of the background factors
(`log⁺|e^b| ≤ |b|`, bounded). Only the root labels have nonzero jets. -/

/-- Below its side, the current scale dominates `e^5 / (5^5 · commonBound)`. -/
private theorem belowSide_scale_ge_family {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (a : ι) (sign : Bool) (j : Fin m) {z : ℂ}
    (hz : z ∈ ((A.test a).geometry.room sign j).belowSide) :
    Real.exp 5 / (5 ^ 5 * A.commonBound) ≤
      (((A.test a).geometry.determination sign j).scale j z).re := by
  have hlow := belowSide_scale_lower (A.test a).geometry hz
  have hconst := (A.test a).geometry.constant_positive
  have hden : 5 ^ 5 * (A.test a).geometry.constant ≤ 5 ^ 5 * A.commonBound :=
    mul_le_mul_of_nonneg_left (A.geometry_bound a) (by positivity)
  exact (div_le_div_of_nonneg_left (Real.exp_pos _).le
    (mul_pos (by positivity) hconst) hden).trans hlow

/-- Entering collars of a band lie below its side. -/
private theorem entering_collar_belowSide {P : FreePath F} (G : AngularGeometry P) {sign : Bool}
    {j : Fin m} (h : 0 < j.val) {z : ℂ}
    (hzc : z ∈ (G.room sign ⟨j.val - 1, by omega⟩).collar) (hzd : z ∈ (G.room sign j).domain) :
    z ∈ (G.room sign j).belowSide := by
  have hj : (j.val - 1) + 1 < m := by omega
  have hside := (Hilbert16.Separation.collar_inward_next G (j := ⟨j.val - 1, by omega⟩) hj hzc).2.2
  have he : (⟨(j.val - 1) + 1, hj⟩ : Fin m) = j := Fin.ext (by simp only; omega)
  rw [he] at hside
  exact ⟨hzd, hside.le⟩

/-- An additive constant is absorbed by a scale bounded below by `δ`. -/
private theorem scale_absorbs (c0 δ Y coeff : ℝ) (hδ : 0 < δ) (hc0 : 0 ≤ c0) (hY : δ ≤ Y)
    (_hcoeff : 0 ≤ coeff) : c0 + coeff * Y ≤ (c0 / δ + coeff) * Y := by
  have hdiv : 0 ≤ c0 / δ := div_nonneg hc0 hδ.le
  have hmul : (c0 / δ) * δ ≤ (c0 / δ) * Y := mul_le_mul_of_nonneg_left hY hdiv
  have hcancel : (c0 / δ) * δ = c0 := div_mul_cancel₀ c0 hδ.ne'
  linarith

/-- The same absorption, with a nonnegative entering term left on both sides. -/
private theorem scale_absorbs_entering (c0 δ Y e coeff : ℝ) (hδ : 0 < δ) (hc0 : 0 ≤ c0)
    (hY : δ ≤ Y) (he : 0 ≤ e) (hcoeff : 0 ≤ coeff) :
    c0 + coeff * Y + coeff * e ≤ (c0 / δ + coeff) * Y + (c0 / δ + coeff) * e := by
  have hmain := scale_absorbs c0 δ Y coeff hδ hc0 hY hcoeff
  have hdiv : 0 ≤ c0 / δ := div_nonneg hc0 hδ.le
  have he' : 0 ≤ (c0 / δ) * e := mul_nonneg hdiv he
  linarith

/-- Room bound of a band background: `(N + 2) c (1 + c²)^(N + 1)`. -/
private def backgroundRoomBound {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) : ℝ :=
  (W.taylorOrder + 2 : ℝ) * A.commonBound *
    (1 + A.commonBound ^ 2) ^ (W.taylorOrder + 1)

private theorem background_value_norm_le {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a)) (a : ι)
    (sign : Bool) (j : Fin m) {z : ℂ} (hz : z ∈ ((A.test a).geometry.room sign j).domain) :
    ‖((E a).background sign j l).jet [] z‖ ≤ backgroundRoomBound A := by
  rw [(E a).background_identity sign j l z hz]
  simpa [backgroundRoomBound] using
    Hilbert16.ExponentialMonomial.norm_band_background_le_room A a sign j l hz

/-- Logarithmic size of one jet of `exp ∘ b`: Faà di Bruno along the sublists, with
`log⁺|e^b| ≤ |b|` and `|b|` bounded on the whole room. -/
private theorem expBackground_logPlusNorm_le {W : PacketRequest m n k b}
    {T : PacketTest F n b W} (E : PacketEvaluation C T) (sign : Bool) (j : Fin m)
    (word : List (ComplexDerivativeSlot (n + k))) {N : ℕ} (hN : word.length ≤ N) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) {G M : ℝ} (hG : 0 ≤ G) (hM : 0 ≤ M)
    (hjets : ∀ v, v.Sublist word → logPlusNorm ((E.background sign j l).jet v z) ≤ G)
    (hval : ‖(E.background sign j l).jet [] z‖ ≤ M) :
    logPlusNorm (complexIndependentJet word
        (repValue (liftedExp (C.background sign j l)) (E.lift sign j) (T.input z))
        (T.input z)) ≤
      Real.log (N.factorial : ℝ) + (N : ℝ) * G + M := by
  classical
  set f := C.background sign j l
  obtain ⟨_W, r, _hW, hzW, htag, hloc⟩ := (E.background sign j l).locally_represented z hz
  obtain ⟨hx, hjet⟩ := hloc z ⟨hzW, hz⟩
  have hne : Nonempty (RepresentativeAt (liftedExp f) (E.lift sign j) (T.input z)) :=
    ⟨⟨r, hx, htag.trans (E.background_lift sign j l)⟩⟩
  set s := hne.some with hs
  have htags : (liftedExp f).tag r = (liftedExp f).tag s.representative := by
    simpa [liftedExp] using (htag.trans (E.background_lift sign j l)).trans s.same_lift.symm
  have hagree := Hilbert16.ExponentialMonomial.representative_jet_agree (liftedExp f) htags hx
    s.contains word
  have hfun : repValue (liftedExp f) (E.lift sign j) (T.input z) =
      (liftedExp f).value s.representative := by
    funext y
    simp only [repValue, dif_pos hne, ← hs]
  have hjetEq : complexIndependentJet word
        (repValue (liftedExp f) (E.lift sign j) (T.input z)) (T.input z) =
      complexIndependentJet word (fun y => Complex.exp (f.value r y)) (T.input z) := by
    rw [hfun]
    simpa [liftedExp] using hagree.symm
  have hsubB : Hilbert16.ExponentialMonomial.SubJetBound (f.value r) (T.input z) word
      (Real.exp G) := by
    intro v hv
    rw [← hjet v]
    exact Hilbert16.ExponentialMonomial.norm_le_exp_of_logPlusNorm (hjets v hv)
  have hexpBound := Hilbert16.ExponentialMonomial.subJetBound_exp (f.domain_open r) (f.smooth r)
    hx (Real.one_le_exp hG) hsubB word (List.Sublist.refl word)
  have hvalNorm : ‖f.value r (T.input z)‖ ≤ M := by
    have hnil : (E.background sign j l).jet [] z = f.value r (T.input z) := by
      rw [hjet []]
      rfl
    rw [← hnil]
    exact hval
  have hExpNorm : ‖Complex.exp (f.value r (T.input z))‖ ≤ Real.exp M := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hvalNorm)
  have hcoeff0 : 0 ≤ (word.length.factorial : ℝ) * (Real.exp G) ^ word.length := by positivity
  have hnorm : ‖complexIndependentJet word (fun y => Complex.exp (f.value r y)) (T.input z)‖ ≤
      (word.length.factorial : ℝ) * Real.exp ((word.length : ℝ) * G + M) := by
    calc
      _ ≤ (word.length.factorial : ℝ) * (Real.exp G) ^ word.length *
            ‖Complex.exp (f.value r (T.input z))‖ := hexpBound
      _ ≤ (word.length.factorial : ℝ) * (Real.exp G) ^ word.length * Real.exp M :=
        mul_le_mul_of_nonneg_left hExpNorm hcoeff0
      _ = (word.length.factorial : ℝ) * Real.exp ((word.length : ℝ) * G) * Real.exp M := by
        rw [← Real.exp_nat_mul]
      _ = (word.length.factorial : ℝ) * Real.exp ((word.length : ℝ) * G + M) := by
        rw [mul_assoc, ← Real.exp_add]
  have hfac1 : (1 : ℝ) ≤ word.length.factorial := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos word.length)
  have hone : (1 : ℝ) ≤ (word.length.factorial : ℝ) *
      Real.exp ((word.length : ℝ) * G + M) := by
    simpa using mul_le_mul hfac1
      (Real.one_le_exp (by positivity : (0 : ℝ) ≤ (word.length : ℝ) * G + M))
      zero_le_one (Nat.cast_nonneg _)
  have hlog : logPlusNorm (complexIndependentJet word (fun y => Complex.exp (f.value r y))
        (T.input z)) ≤
      Real.log (word.length.factorial : ℝ) + (word.length : ℝ) * G + M := by
    unfold logPlusNorm
    calc
      Real.log (max 1 ‖complexIndependentJet word (fun y => Complex.exp (f.value r y))
          (T.input z)‖) ≤
          Real.log ((word.length.factorial : ℝ) * Real.exp ((word.length : ℝ) * G + M)) :=
        Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (max_le hone hnorm)
      _ = Real.log (word.length.factorial : ℝ) +
          Real.log (Real.exp ((word.length : ℝ) * G + M)) :=
        Real.log_mul (ne_of_gt (by exact_mod_cast Nat.factorial_pos word.length))
          (ne_of_gt (Real.exp_pos _))
      _ = Real.log (word.length.factorial : ℝ) + ((word.length : ℝ) * G + M) := by
        rw [Real.log_exp]
      _ = Real.log (word.length.factorial : ℝ) + (word.length : ℝ) * G + M := by ring
  rw [hjetEq]
  refine hlog.trans ?_
  have hfacN : (word.length.factorial : ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_le hN
  have hlogN : Real.log (word.length.factorial : ℝ) ≤ Real.log (N.factorial : ℝ) :=
    Real.log_le_log (by exact_mod_cast Nat.factorial_pos word.length) hfacN
  have hmul : (word.length : ℝ) * G ≤ (N : ℝ) * G :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) hG
  linarith

/-- The actual background-exponential label bounds retain their original
source lists and both relative half factors together with common precision
and reserve on the same bounds.
Source: 03-separation.tex:174–204; 04-calculus.tex:403–489. -/
theorem expBackgroundLabelBounds_with_source_controls_exists :
    ∀ (BA : BandAtlas (expBackgroundBandData C D p hp hp0 l next control)) (R : PacketRequest m n k b)
      (hR : PrefixTailRequest p 0 R), TailUsesGuarded R →
      ∀ (W : PacketRequest m n k b) (hW : (symbolDemand C p hp R).Refines W)
      (ι : Type) (A : ControlledPacketTests F b W ι)
      (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E) (K : ℝ),
      PacketLabelGrowth A E (symbolDemand C p hp R) K →
        ∃ LB : TailLabelBoundsOn (bandPart p 0 R) BA.atlas A E B
          (fun a => expBackgroundEval C D p hp hp0 l next control BA R hR W hW (A.test a) (E a)),
          IndependentDerivatives.TailSourceFactorOutput B LB (1 / 2 : ℝ) := by
  intro BA R hR hG W hW ι A E B K hK
  obtain ⟨Hs, hHs, count, prec, P, reserve, hprec, hres0, hres1, hcommon, hreserve, hsrc⟩ :=
    expBackgroundSources_with_source_controls_exists C D p hp hp0 l next control
      BA R hR hG W hW ι A E B K hK
  obtain ⟨H₀, hH₀, hg⟩ := hK
  set M := backgroundRoomBound A with hMdef
  set δ := Real.exp 5 / (5 ^ 5 * A.commonBound) with hδdef
  set N := wordBound R with hNdef
  set c0 := Real.log (N.factorial : ℝ) + M with hc0def
  set absorb := c0 / δ with habsdef
  set cG := absorb + (N : ℝ) * |K| with hcGdef
  set cS := absorb + (N : ℝ) * B.constant with hcSdef
  set c := max 1 (max P (max cG cS)) with hcdef
  have hApos : 0 < A.commonBound := A.commonBound_positive
  have hM0 : 0 ≤ M := by
    rw [hMdef]; unfold backgroundRoomBound; positivity
  have hδpos : 0 < δ := by rw [hδdef]; positivity
  have hlog0 : 0 ≤ Real.log (N.factorial : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos N))
  have hc00 : 0 ≤ c0 := by rw [hc0def]; linarith
  have hBc : 0 < B.constant := B.constant_positive
  have hK0 : 0 ≤ |K| := abs_nonneg K
  have hc1 : 1 ≤ c := le_max_left _ _
  have hcpos : 0 < c := lt_of_lt_of_le zero_lt_one hc1
  have hcP : P ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hcG : cG ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hcS : cS ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  set H : RateThreshold m :=
    ⟨H₀.comparisons ++ B.threshold.comparisons ++ Hs.comparisons⟩ with hHdef
  have hHB : ∀ e ∈ B.threshold.comparisons, e ∈ H.comparisons := fun e he =>
    List.mem_append_left _ (List.mem_append_right _ he)
  have hHS : ∀ e ∈ Hs.comparisons, e ∈ H.comparisons := fun e he => List.mem_append_right _ he
  obtain ⟨sources, hcount, hprecs, hpref, hcost, hjoin, horigin⟩ := hsrc H hHB hHS
  have hr₂ : ∀ a u, H.Ready (A.test a).path u → H₀.Ready (A.test a).path u :=
    fun a u hr e he => hr e (List.mem_append_left _ (List.mem_append_left _ he))
  have hr₃ : ∀ a u, H.Ready (A.test a).path u → B.threshold.Ready (A.test a).path u :=
    fun a u hr e he => hr e (hHB e he)
  have hzero : logPlusNorm (0 : ℂ) = 0 := by unfold logPlusNorm; simp
  have back : R.backstep ≤ W.backstep := hW.2.2.2.2.2.2.2.2.2.2.1
  have hreqS : ∀ sign l', RequestedBackgroundLabel (symbolDemand C p hp R) sign p 0 l' :=
    fun sign l' => ⟨_, symbolRootBackground C p hp R sign l', rfl, rfl, rfl, Or.inl rfl⟩
  have hreqW : ∀ sign l', RequestedBackgroundLabel W sign p 0 l' :=
    fun sign l' => ⟨_, hW.2.2.2.1 _ (symbolRootBackground C p hp R sign l'), rfl, rfl, rfl, Or.inl rfl⟩
  have hderiv : (bandPart p 0 R).derivatives = R.derivatives := by
    unfold bandPart tailRequested
    rfl
  have hlen : ∀ word ∈ (bandPart p 0 R).derivatives, word.length ≤ N :=
    fun word hw => by
      rw [hNdef, wordBound, ← hderiv]
      exact Finset.le_sup (f := List.length) hw
  have hwordS : ∀ word ∈ (bandPart p 0 R).derivatives, ∀ v, v.Sublist word →
      v ∈ (symbolDemand C p hp R).derivatives := by
    intro word hw v hv
    exact mem_jetWords.mpr ((hv.length_le).trans ((hlen word hw).trans (Nat.le_succ _)))
  have hwordW : ∀ word ∈ (bandPart p 0 R).derivatives, ∀ v, v.Sublist word →
      v ∈ W.derivatives := fun word hw v hv => hW.2.2.1 (hwordS word hw v hv)
  have hdom_of_label : ∀ a sign (j : Fin m) (α : Space j.val) (z : ℂ),
      z ∈ ((A.test a).geometry.room sign j).domain →
      ((⟨j.castSucc, α⟩ : PacketLabel m) = ⟨p.castSucc, 0⟩ →
        z ∈ ((A.test a).geometry.room sign p).domain) := by
    intro a sign j α z hz hlab
    have hj : j = p := Fin.castSucc_injective _ (congrArg Sigma.fst hlab)
    subst hj
    exact hz
  have hsplit : ∀ a sign (j : Fin m) (α : Space j.val) word z (bound : ℝ), 0 ≤ bound →
      ((⟨j.castSucc, α⟩ : PacketLabel m) = ⟨p.castSucc, 0⟩ →
        z ∈ ((A.test a).geometry.room sign p).domain) →
      (j = p → α = 0 → logPlusNorm (complexIndependentJet word
        (repValue (liftedExp (C.background sign p l)) ((E a).lift sign p) ((A.test a).input z))
        ((A.test a).input z)) ≤ bound) →
      logPlusNorm (((expBackgroundEval C D p hp hp0 l next control BA R hR W hW (A.test a) (E a)).raw
        sign ⟨j.castSucc, α⟩).jet word z) ≤ bound := by
    intro a sign j α word z bound hb hdom hjet
    have spec := expBackgroundEval_spec C D p hp hp0 l next control BA R hR W hW (A.test a) (E a)
    by_cases hlab : (⟨j.castSucc, α⟩ : PacketLabel m) = ⟨p.castSucc, 0⟩
    · have hj : j = p := Fin.castSucc_injective _ (congrArg Sigma.fst hlab)
      subst hj
      have hα : α = 0 := eq_of_heq (Sigma.mk.inj_iff.mp hlab).2
      subst hα
      rw [spec.2.1 sign word z (hdom hlab)]
      exact hjet rfl rfl
    · rw [spec.2.2 sign _ hlab word z, hzero]
      exact hb
  have hraw_le : ∀ a sign (j : Fin m) {z : ℂ} (hz : z ∈ ((A.test a).geometry.room sign j).domain)
      {G : ℝ} (word) (hw : word ∈ (bandPart p 0 R).derivatives),
      (∀ v, v.Sublist word →
        logPlusNorm (((E a).backgroundRaw l sign ⟨j.castSucc, 0⟩).jet v z) ≤ G) →
      0 ≤ G →
      logPlusNorm (complexIndependentJet word
        (repValue (liftedExp (C.background sign j l)) ((E a).lift sign j) ((A.test a).input z))
        ((A.test a).input z)) ≤
        Real.log (N.factorial : ℝ) + (N : ℝ) * G + M := by
    intro a sign j z hz G word hw hbg hG
    exact expBackground_logPlusNorm_le C l (E := E a) sign j word (hlen word hw) hz hG hM0
      (fun v hv => by
        rw [← (E a).background_zero_value l sign j v z hz]
        exact hbg v hv)
      (background_value_norm_le C l A E a sign j hz)
  have hto_cG_entering : ∀ {Y e G : ℝ}, δ ≤ Y → 0 ≤ e → G = |K| * Y + |K| * e →
      Real.log (N.factorial : ℝ) + (N : ℝ) * G + M ≤ c * Y + c * e := by
    intro Y e G hY he hG
    have hcoeff : 0 ≤ (N : ℝ) * |K| := mul_nonneg (Nat.cast_nonneg _) hK0
    calc
      Real.log (N.factorial : ℝ) + (N : ℝ) * G + M = c0 + (N : ℝ) * (|K| * Y + |K| * e) := by
        rw [hG, hc0def]; ring
      _ = c0 + ((N : ℝ) * |K|) * Y + ((N : ℝ) * |K|) * e := by ring
      _ ≤ (c0 / δ + (N : ℝ) * |K|) * Y + (c0 / δ + (N : ℝ) * |K|) * e :=
        scale_absorbs_entering c0 δ Y e _ hδpos hc00 hY he hcoeff
      _ = cG * Y + cG * e := by rw [← habsdef, ← hcGdef]
      _ ≤ c * Y + c * e := by
        have h1 := mul_le_mul_of_nonneg_right hcG (hδpos.le.trans hY)
        have h2 := mul_le_mul_of_nonneg_right hcG he
        linarith
  have hto_cG : ∀ {Y G : ℝ}, δ ≤ Y → G = |K| * Y →
      Real.log (N.factorial : ℝ) + (N : ℝ) * G + M ≤ c * Y := by
    intro Y G hY hG
    have hcoeff : 0 ≤ (N : ℝ) * |K| := mul_nonneg (Nat.cast_nonneg _) hK0
    calc
      Real.log (N.factorial : ℝ) + (N : ℝ) * G + M = c0 + ((N : ℝ) * |K|) * Y := by
        rw [hG, hc0def]; ring
      _ ≤ (c0 / δ + (N : ℝ) * |K|) * Y := scale_absorbs c0 δ Y _ hδpos hc00 hY hcoeff
      _ = cG * Y := by rw [← habsdef, ← hcGdef]
      _ ≤ c * Y := mul_le_mul_of_nonneg_right hcG (hδpos.le.trans hY)
  have hto_cS : ∀ {Y G : ℝ}, δ ≤ Y → G = B.constant * Y →
      Real.log (N.factorial : ℝ) + (N : ℝ) * G + M ≤ c * Y := by
    intro Y G hY hG
    have hcoeff : 0 ≤ (N : ℝ) * B.constant := mul_nonneg (Nat.cast_nonneg _) hBc.le
    calc
      Real.log (N.factorial : ℝ) + (N : ℝ) * G + M = c0 + ((N : ℝ) * B.constant) * Y := by
        rw [hG, hc0def]; ring
      _ ≤ (c0 / δ + (N : ℝ) * B.constant) * Y := scale_absorbs c0 δ Y _ hδpos hc00 hY hcoeff
      _ = cS * Y := by rw [← habsdef, ← hcSdef]
      _ ≤ c * Y := mul_le_mul_of_nonneg_right hcS (hδpos.le.trans hY)
  have hgrowth : ∀ a sign (j : Fin m) α word, word ∈ (bandPart p 0 R).derivatives →
      ∀ z ∈ ((A.test a).geometry.room sign j).belowSide,
      (A.test a).workingAnchor - R.backstep ≤ z.re → H.Ready (A.test a).path z.re →
      logPlusNorm (((expBackgroundEval C D p hp hp0 l next control BA R hR W hW (A.test a) (E a)).raw
        sign ⟨j.castSucc, α⟩).jet word z) ≤
        c * (((A.test a).geometry.determination sign j).scale j z).re +
          c * (A.test a).path.enteringExceptional j := by
    intro a sign j α word hw z hz start hr
    set Y := (((A.test a).geometry.determination sign j).scale j z).re
    set e := (A.test a).path.enteringExceptional j
    have hzdom := BandRoom.belowSide_subset_domain _ hz
    have hYδ := belowSide_scale_ge_family A a sign j hz
    have hYpos : 0 < Y := (A.test a).geometry.scale_re_positive le_rfl hzdom
    have he0 : 0 ≤ e := (A.test a).path.enteringExceptional_nonnegative j
    refine hsplit a sign j α word z (c * Y + c * e) (by nlinarith [hcpos, hYpos.le, he0])
      (hdom_of_label a sign j α z hzdom) (fun hj _ => ?_)
    subst hj
    have hbg : ∀ v, v.Sublist word →
        logPlusNorm (((E a).backgroundRaw l sign ⟨j.castSucc, 0⟩).jet v z) ≤
          |K| * Y + |K| * e := by
      intro v hv
      have hraw := hg.background_raw_growth a sign j 0 l (hreqS sign l) v (hwordS word hw v hv)
        z hz ⟨(sub_le_sub_left back _).trans start, hr₂ a _ hr⟩
          (symbolRootBackground_used C j hp R (A.test a) sign l hz)
      have hKY : K * Y ≤ |K| * Y := mul_le_mul_of_nonneg_right (le_abs_self K) hYpos.le
      have hKe : K * e ≤ |K| * e := mul_le_mul_of_nonneg_right (le_abs_self K) he0
      linarith
    have hb := hraw_le a sign j hzdom word hw hbg (by positivity)
    exact (hb.trans (hto_cG_entering hYδ he0 rfl))
  have hsafe_point : ∀ a sign word, word ∈ (bandPart p 0 R).derivatives →
      ∀ z ∈ ((A.test a).geometry.room sign p).belowSide, H.Ready (A.test a).path z.re →
      (∀ v, v.Sublist word →
        logPlusNorm (((E a).backgroundRaw l sign ⟨p.castSucc, 0⟩).jet v z) ≤
          B.constant * (((A.test a).geometry.determination sign p).scale p z).re) →
      logPlusNorm (complexIndependentJet word
        (repValue (liftedExp (C.background sign p l)) ((E a).lift sign p) ((A.test a).input z))
        ((A.test a).input z)) ≤
        c * (((A.test a).geometry.determination sign p).scale p z).re := by
    intro a sign word hw z hz _hr hbg
    set Y := (((A.test a).geometry.determination sign p).scale p z).re
    have hzdom := BandRoom.belowSide_subset_domain _ hz
    have hYδ := belowSide_scale_ge_family A a sign p hz
    have hG' : 0 ≤ B.constant * Y := mul_nonneg hBc.le (hδpos.le.trans hYδ)
    have hb := hraw_le a sign p hzdom word hw hbg hG'
    exact hb.trans (hto_cS hYδ rfl)
  have orig (a : ι) := (A.test a).ownerRegion_onTail_subset
    (expBackgroundEval C D p hp hp0 l next control BA R hR W hW (A.test a) (E a)).room
  let LB : TailLabelBoundsOn (bandPart p 0 R) BA.atlas A E B
      (fun a => expBackgroundEval C D p hp hp0 l next control BA R hR W hW (A.test a) (E a)) := by
    refine {
      constant := c
      constant_positive := hcpos
      threshold := H
      threshold_expressions := ?_
      threshold_base := hHB
      cap_control := by
        intro i j k hij hjk leading free ε hε
        obtain ⟨U, hU⟩ := A.cap_control i j k hij hjk leading free ε hε
        exact ⟨U, fun q u hu hs => hU q u hu ((sub_le_sub_left back _).trans hs)⟩
      coverage := fun a _ _ _ _ used => expBackgroundEval_covers C D p hp hp0 l next control
        BA R hR W hW (A.test a) (E a) used
      growth := fun a sign j α word hw z hz =>
        hgrowth a sign j α word hw z (orig a sign j .band hz.1.1) hz.1.2.1 hz.1.2.2
      side_growth := ?_
      safe_columns := ?_
      sourceCount := count
      sourcePrecision := prec
      sourcePrecision_positive := hprec
      sources := sources
      source_count := hcount
      source_precision := hprecs
      source_prefactor := fun a sign j α ha word hw direction q =>
        (hpref a sign j α ha word hw direction q).trans hcP
      source_cost := hcost
      lossFactor := N
      lossFactor_nonnegative := Nat.cast_nonneg _
      lossOffset := c0
      lossOffset_nonnegative := hc00
      losses := ?_
      join_losses := ?_ }
    · intro e he
      simp only [hHdef, List.mem_append] at he
      rcases he with (he | he) | he
      · exact hH₀ e he
      · exact B.threshold_expressions e he
      · exact hHs e he
    · intro a sign j α word hw z hall _
      have hz : z ∈ ((A.test a).geometry.room sign j).fringe := orig a sign j .fringe hall.1
      have hr : H.Ready (A.test a).path z.re := hall.2.2
      set Y := (((A.test a).geometry.determination sign j).scale j z).re
      have hzb := BandRoom.fringe_subset_belowSide _ hz
      have hzdom := BandRoom.belowSide_subset_domain _ hzb
      have hYδ := belowSide_scale_ge_family A a sign j hzb
      have hYpos : 0 < Y := (A.test a).geometry.scale_re_positive le_rfl hzdom
      refine hsplit a sign j α word z (c * Y) (by nlinarith [hcpos, hYpos.le])
        (hdom_of_label a sign j α z hzdom) (fun hj _ => ?_)
      subst hj
      have hbg : ∀ v, v.Sublist word →
          logPlusNorm (((E a).backgroundRaw l sign ⟨j.castSucc, 0⟩).jet v z) ≤ |K| * Y := by
        intro v hv
        have hraw := hg.background_raw_side a sign j 0 l (hreqS sign l) v (hwordS word hw v hv)
          z hz ⟨(sub_le_sub_left back _).trans hall.2.1, hr₂ a _ hr⟩
            (symbolRootBackground_used C j hp R (A.test a) sign l hzb)
        have hKY : K * Y ≤ |K| * Y := mul_le_mul_of_nonneg_right (le_abs_self K) hYpos.le
        linarith
      have hb := hraw_le a sign j hzdom word hw hbg (by positivity)
      exact hb.trans (hto_cG hYδ rfl)
    · intro a u hu sign j α word hw z hall column
      have hz : z ∈ ((A.test a).geometry.room sign j).belowSide := orig a sign j .band hall.1.1
      have hr : H.Ready (A.test a).path z.re := hall.1.2.2
      refine hsplit a sign j α word z _ (mul_nonneg hcpos.le
        ((A.test a).geometry.scale_re_positive le_rfl hz.1).le)
        (hdom_of_label a sign j α z hz.1) (fun hj _ => ?_)
      subst hj
      exact hsafe_point a sign word hw z hz hr (fun v hv =>
        columnPoint_background hu sign j 0 l (hreqW sign l) v (hwordW word hw v hv) hz
          ⟨(sub_le_sub_left back _).trans hall.1.2.1, hr₃ a _ hr⟩
          (symbolRootBackground_prepared C j hp hW (A.test a) sign l hz) column)
    · intro eta c hEta hc a sign j z U hz hL hScales sign' α hα word hw hzL
      have hV0 : 0 ≤ eta * U + c := by
        have h := hScales sign j j le_rfl hz
        have := logPlusNorm_nonneg (((A.test a).geometry.determination sign j).scale j z)
        have := abs_nonneg (((A.test a).geometry.determination sign j).scale j z).re
        linarith
      set V := eta * U + c
      obtain ⟨jα, α'⟩ := α
      have hband : jα.val = p.val := bandPart_label_level hα.requestedMainLabel
      have hjα : jα = (p.castSucc : Fin (m + 1)) := Fin.ext (by simp [hband])
      subst hjα
      refine hsplit a sign' p α' word z ((N : ℝ) * V + c0)
        (by exact add_nonneg (mul_nonneg (Nat.cast_nonneg N) hV0) hc00)
        (fun hlab => by
          have spec := expBackgroundEval_spec C D p hp hp0 l next control BA R hR W hW (A.test a) (E a)
          have hα0 : α' = 0 := eq_of_heq (Sigma.mk.inj_iff.mp hlab).2
          subst hα0
          have h := TailEvalOn.mem_room_of_mem_lossDomain (α := ⟨p.castSucc, 0⟩) (by simp) hzL
          exact h)
        (fun _ hα0 => ?_)
      subst hα0
      have spec := expBackgroundEval_spec C D p hp hp0 l next control BA R hR W hW (A.test a) (E a)
      have hzp : z ∈ ((A.test a).geometry.room sign' p).domain := by
        have h := TailEvalOn.mem_room_of_mem_lossDomain (α := ⟨p.castSucc, 0⟩) (by simp) hzL
        exact h
      have below : z ∈ ((A.test a).geometry.room sign' p).belowSide := by
        unfold TailEvalOn.lossDomain at hzL
        rw [dif_pos (show p.castSucc.val < m from p.isLt)] at hzL
        exact hzL.1
      have hbg : ∀ v, v.Sublist word →
          logPlusNorm (((E a).backgroundRaw l sign' ⟨p.castSucc, 0⟩).jet v z) ≤ V :=
        fun v hv => hL.2.1 sign' p 0 l (hreqW sign' l) v (hwordW word hw v hv)
          (symbolRootBackground_prepared C p hp hW (A.test a) sign' l below)
          ((E a).background_zero_prefix l sign' p hzp)
      have hb := hraw_le a sign' p hzp word hw hbg hV0
      calc
        _ ≤ Real.log (N.factorial : ℝ) + (N : ℝ) * V + M := hb
        _ = (N : ℝ) * V + c0 := by rw [hc0def]; ring
    · intro eta c hEta hc a j z hJ sign band α hjl hα word hw hzl hzL
      have hV0 : 0 ≤ eta * (A.test a).path.joinCost j z.re + c := by
        have h := hJ.2.2.2 sign band band hjl le_rfl hzl
        have := logPlusNorm_nonneg (((A.test a).geometry.determination sign band).scale band z)
        have := abs_nonneg (((A.test a).geometry.determination sign band).scale band z).re
        linarith
      set V := eta * (A.test a).path.joinCost j z.re + c
      have hband : band.val = p.val := bandPart_label_level hα.requestedMainLabel
      have hband' : band = p := Fin.ext hband
      subst hband'
      refine hsplit a sign band α word z ((N : ℝ) * V + c0)
        (by exact add_nonneg (mul_nonneg (Nat.cast_nonneg N) hV0) hc00)
        (fun _ => hzl) (fun _ hα0 => ?_)
      subst hα0
      have hbg : ∀ v, v.Sublist word →
          logPlusNorm (((E a).background sign band l).jet v z) ≤ V :=
        fun v hv => hJ.2.2.1 sign band l hjl v (hwordW word hw v hv) hzl
      have hb := expBackground_logPlusNorm_le C l (E := E a) sign band word (hlen word hw) hzl hV0
        hM0 (fun v hv => hbg v hv) (background_value_norm_le C l A E a sign band hzl)
      calc
        _ ≤ Real.log (N.factorial : ℝ) + (N : ℝ) * V + M := hb
        _ = (N : ℝ) * V + c0 := by rw [hc0def]; ring

  refine ⟨LB, {
    factor_nonnegative := by norm_num
    common_precision := hcommon
    reserve_dominates := ⟨reserve, hreserve, hres1, ?_⟩
    sources_retained := ?_ }⟩
  · intro a sign j α ha word hw direction q r hr
    obtain ⟨s, eq, hm, hs, hj, active, cmp⟩ := hjoin a sign j α ha word hw direction q r hr
    exact ⟨s, eq, hm, hs, hj, fun z hz => active z
        (orig a sign j .band hz.1.1.1).1 hz.1.1.2.2 hz.2, cmp⟩
  · intro a sign j α ha word hw direction q
    obtain ⟨s, hm, hs, hj, mech, cost, prec, lower, active⟩ := horigin a sign j α ha word hw direction q
    exact ⟨s, hm, hs, hj, mech, cost, prec, lower,
      fun z hz => active z
        (orig a sign j .band hz.1.1.1).1 hz.1.1.2.2 hz.2⟩

/-- Label bounds of the background exponential along every family with the packet's
differentiated bounds. Source: 03-separation.tex:91–205; 04-calculus.tex:101–127,403–489. -/
theorem expBackgroundLabelBounds_exists
    (hsrc : type_of% (expBackgroundSources_exists C D p hp hp0 l next control)) :
    ∀ (BA : BandAtlas (expBackgroundBandData C D p hp hp0 l next control)) (R : PacketRequest m n k b)
      (hR : PrefixTailRequest p 0 R), TailUsesGuarded R →
      ∀ (W : PacketRequest m n k b) (hW : (symbolDemand C p hp R).Refines W)
      (ι : Type) (A : ControlledPacketTests F b W ι)
      (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E) (K : ℝ),
      PacketLabelGrowth A E (symbolDemand C p hp R) K →
        Nonempty (TailLabelBoundsOn (bandPart p 0 R) BA.atlas A E B
          (fun a => expBackgroundEval C D p hp hp0 l next control BA R hR W hW (A.test a) (E a))) := by
  intro BA R hR hG W hW ι A E B K hK
  obtain ⟨LB, _⟩ := expBackgroundLabelBounds_with_source_controls_exists C D p hp hp0 l next control
    BA R hR hG W hW ι A E B K hK
  exact ⟨LB⟩

end

end Hilbert16.OwningSymbols
