import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.BackstepRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.ExponentialMonomial.JetBoundDef
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.BandApprox
import Hilbert16.OwningSymbols.ExpBackgroundDefs
import Hilbert16.OwningSymbols.ExpBackgroundEval
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.NeedCeiling
import Hilbert16.OwningSymbols.Pending.BackgroundSeriesApprox
import Hilbert16.OwningSymbols.Pending.ExpBackgroundApprox
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
/-!
# Band transitions of a background exponential

Source: 04-calculus.tex:101–109,141–158,315–354.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Transport of a representative at a point along an equality of lifted functions. -/
private def repAtOfEq {d : ℕ} {f g : LiftedFunction Tag d} (h : f = g) {t : Tag}
    {x : ComplexSpace d} (r : RepresentativeAt g t x) : RepresentativeAt f t x := h ▸ r

private theorem repAtOfEq_spec {d : ℕ} {f g : LiftedFunction Tag d} (h : f = g) {t : Tag}
    {x : ComplexSpace d} (r : RepresentativeAt g t x) :
    f.value (repAtOfEq h r).representative = g.value r.representative ∧
      f.domain (repAtOfEq h r).representative = g.domain r.representative ∧
      f.tag (repAtOfEq h r).representative = t := by
  subst h
  exact ⟨rfl, rfl, r.same_lift⟩

private theorem inChild_child (i : Fin m) (_hi : i.val + 1 < m) (a : ℝ) :
    InChild i (0 : Space i.val) a (PacketLabel.child i 0 a) := by
  refine ⟨by simp [PacketLabel.child], fun l => ?_, ?_⟩
  · simp [PacketLabel.child, Fin.snoc, l.isLt]
  · simp [PacketLabel.child, Fin.snoc]

namespace TailSeries

variable {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}

/-- The first exponent of the support above `M`, or `M + 1` when none lies below it. -/
private def cutoffAbove (s : TailSeries C D i hi) (M : ℝ) : ℝ :=
  ((s.terms (M + 1)).filter (fun a => M < a)).fold min (M + 1) id

private theorem lt_cutoffAbove (s : TailSeries C D i hi) (M : ℝ) : M < s.cutoffAbove M := by
  unfold cutoffAbove
  rw [Finset.lt_fold_min]
  refine ⟨by linarith, fun a ha => (Finset.mem_filter.mp ha).2⟩

private theorem cutoffAbove_le (s : TailSeries C D i hi) (M : ℝ) : s.cutoffAbove M ≤ M + 1 := by
  unfold cutoffAbove
  rw [Finset.fold_min_le]
  exact Or.inl le_rfl

end TailSeries

/-- The smallest gap between a requested band budget and the first exponent above it. -/
private def seriesGap {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} (s : TailSeries C D i hi) (R : PacketRequest m n k b) : ℝ :=
  ((bandTransitions i R).map fun t => s.cutoffAbove t.budget - t.budget).foldr min 1

private theorem seriesGap_pos {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} (s : TailSeries C D i hi) (R : PacketRequest m n k b) :
    0 < seriesGap s R := by
  refine foldr_min_one_pos _ fun x hx => ?_
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
  linarith [s.lt_cutoffAbove t.budget]

private theorem seriesGap_le {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} (s : TailSeries C D i hi) (R : PacketRequest m n k b)
    {t : TransitionRequest m} (ht : t ∈ bandTransitions i R) :
    seriesGap s R ≤ s.cutoffAbove t.budget - t.budget :=
  foldr_min_one_le _ _ (List.mem_map.mpr ⟨t, ht, rfl⟩)

/-- On a band room the current scale has nonnegative real part. -/
private theorem bandScale_re_nonneg {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (a : ι) (sign : Bool) (j : Fin m) {z : ℂ}
    (hz : z ∈ ((A.test a).geometry.room sign j).domain) :
    0 ≤ (((A.test a).geometry.determination sign j).scale j z).re := by
  have href := (A.test a).geometry.reference_positive sign j j z.re hz.1
  have hpositive : 0 < (A.test a).path.scale j z.re /
      (1 + (A.test a).path.referenceLog j z.re) ^ (A.test a).geometry.bufferPower :=
    div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
  exact le_of_lt (hpositive.trans_le
    ((A.test a).geometry.retained_buffer sign j j z le_rfl hz))

section

variable (C : PacketCore Tag F n b) (D : PacketData C) (p : Fin m) (hp : p.val + 1 < m)
  (hp0 : 0 < p.val) (l : Fin m) (next : CoefTail C D (nextBand p hp) 0)
  (control : ExpBackgroundProductControl C D p hp l next)

/-- The band-`p` transitions of the background exponential. Source:
04-calculus.tex:101–109,141–158,315–354. The finite order and retained gaps stay fixed on a longer
backward interval, 03-separation.tex:1380–1392 and 04-calculus.tex:46–77,288–313. -/
theorem expBackgroundTransitions_exists (hnext : next.fn = fun sign => liftedExp (C.background sign (nextBand p hp) l))
    (hA : type_of% (expBackgroundApprox_exists C D p hp l next control
      (backgroundSeries_approx_items C D p hp l) hnext)) :
    ∃ sideNeed : PacketRequest m n k b → ℝ → ℝ,
      (∀ (R : PacketRequest m n k b) (W K : ℝ), sideNeed (R.raiseSideWeight W) K = sideNeed R K) ∧
      (∀ (R : PacketRequest m n k b) c (hc : R.backstep ≤ c) K,
        sideNeed (R.withBackstep c hc) K = sideNeed R K) ∧
      (NeedBeforeCeiling sideNeed ∧
      ∀ (BA : BandAtlas (expBackgroundBandData C D p hp hp0 l next control)) (R : PacketRequest m n k b)
        (hR : PrefixTailRequest p 0 R), TailUsesGuarded R →
        ∀ (W : PacketRequest m n k b) (hW : (symbolDemand C p hp R).Refines W)
        (ι : Type) (A : ControlledPacketTests F b W ι)
        (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E) (K : ℝ),
        PacketLabelGrowth A E (symbolDemand C p hp R) K → sideNeed R K ≤ R.minimumSideWeight →
          ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
            ∃ K' : ℝ, Nonempty (∀ t ∈ (bandPart p 0 R).transitions,
              TailTransitionOn (bandPart p 0 R) BA.atlas A E
                (fun a => expBackgroundEval C D p hp hp0 l next control BA R hR W hW (A.test a) (E a)) t H K')) := by
  classical
  have hε : ∀ R : PacketRequest m n k b,
      0 < seriesGap (expBackgroundSeries C D p hp l next control) R / 2 :=
    fun R => half_pos (seriesGap_pos _ R)
  refine ⟨fun R K => (hA _ (hε R)).choose R K, fun R W K => (hA _ (hε R)).choose_spec.1 R W K,
    fun R c hc K => (hA _ (hε R)).choose_spec.2.1 R c hc K, ?_, ?_⟩
  · intro R R' h K
    have hg : seriesGap (expBackgroundSeries C D p hp l next control) R' / 2 =
        seriesGap (expBackgroundSeries C D p hp l next control) R / 2 := by
      unfold seriesGap bandTransitions
      rw [h.transitions]
    have key : ∀ (e₁ e₂ : ℝ) (h₁ : 0 < e₁) (h₂ : 0 < e₂), e₁ = e₂ → (hA e₁ h₁).choose = (hA e₂ h₂).choose := by
      intro e₁ e₂ h₁ h₂ he
      subst he
      rfl
    show (hA _ (hε R)).choose R K = (hA _ (hε R')).choose R' K
    rw [key _ _ (hε R') (hε R) hg]
    exact (hA _ (hε R)).choose_spec.2.2.1 R R' h K
  intro BA R hR hG W hW ι A E B K hK hside
  set s := expBackgroundSeries C D p hp l next control with hs
  obtain ⟨-, -, -, happ⟩ := (hA _ (hε R)).choose_spec
  have ap := fun t (ht : t ∈ bandTransitions p R) => happ R hR hG W hW ι A E B K hK hside t ht
  have KH := fun t (ht : t ∈ bandTransitions p R) =>
    (ap t ht).approx (s.cutoffAbove t.budget) (s.cutoffAbove_le t.budget)
  let H : RateThreshold m :=
    ⟨B.threshold.comparisons ++ (bandTransitions p R).attach.flatMap fun t => (KH t.1 t.2).choose_spec.choose.comparisons⟩
  let K' : ℝ := ((bandTransitions p R).attach.map fun t => |(KH t.1 t.2).choose|).foldr max 0
  refine ⟨H, ?_, K', ⟨fun t ht => ?_⟩⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact B.threshold_expressions e he
    obtain ⟨t, _, he⟩ := List.mem_flatMap.mp he
    exact (KH t.1 t.2).choose_spec.choose_spec.1 e he
  have ht' : t ∈ bandTransitions p R := ht
  have hH : ∀ a u, H.Ready (A.test a).path u →
      (KH t ht').choose_spec.choose.Ready (A.test a).path u := fun a u hr e he =>
    hr e (List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨t, ht'⟩, List.mem_attach _ _, he⟩))
  have hHB : ∀ e ∈ B.threshold.comparisons, e ∈ H.comparisons :=
    fun e he => List.mem_append_left _ he
  have back : R.backstep ≤ W.backstep := hW.2.2.2.2.2.2.2.2.2.2.1
  have hKt : |(KH t ht').choose| ≤ K' :=
    le_foldr_max_zero _ _ (List.mem_map.mpr ⟨⟨t, ht'⟩, List.mem_attach _ _, rfl⟩)
  have hgap := seriesGap_le s R ht'
  have hbound := (KH t ht').choose_spec.choose_spec.2
  have hreps := (ap t ht').reps
  have hcle := s.cutoffAbove_le t.budget
  have hband : t.band = p := of_decide_eq_true (List.mem_filter.mp ht').2
  have hpre := (hR.2 t (List.mem_filter.mp ht').1).2
  rcases t with ⟨sign, band, pv, M⟩
  dsimp only at hband hpre hgap hbound hreps hcle hKt hH ⊢
  subst hband
  have hpv : pv = 0 := funext fun l => hpre l l.isLt
  subst hpv
  set c := s.cutoffAbove M with hc
  have hdom : ∀ a z, z ∈ bandFringe A E a sign band →
      z ∈ ((A.test a).geometry.room sign band).domain := fun a z hz => hz.1.1
  have pnon : ∀ a z, z ∈ bandFringe A E a sign band →
      Nonempty (RepresentativeAt (liftedExp (C.background sign band l)) ((E a).lift sign band)
        ((A.test a).input z)) := by
    intro a z hz
    obtain ⟨_, r, _, hzW, htag, hd⟩ :=
      ((E a).background sign band l).locally_represented z (hdom a z hz)
    exact ⟨⟨r, (hd z ⟨hzW, hdom a z hz⟩).1,
      htag.trans ((E a).background_lift sign band l)⟩⟩
  have lnon : ∀ a z, z ∈ bandFringe A E a sign band →
      Nonempty (RepresentativeAt (C.logarithm sign band band) ((E a).lift sign band)
        ((A.test a).input z)) := by
    intro a z hz
    obtain ⟨_, r, _, hzW, htag, hd⟩ :=
      ((E a).logarithm sign band band).locally_represented z (hdom a z hz)
    exact ⟨⟨r, (hd z ⟨hzW, hdom a z hz⟩).1, htag.trans ((E a).logarithm_lift sign band band)⟩⟩
  have cnon : ∀ a z, z ∈ bandFringe A E a sign band → ∀ c' ∈ s.terms c,
      Nonempty (RepresentativeAt ((s.coef c').fn sign) ((E a).lift sign ⟨band.val + 1, hp⟩)
        ((A.test a).input z)) := fun a z hz c' hc' =>
    hreps c' ((s.mem_terms _ _).mp hc').1 (lt_of_lt_of_le ((s.mem_terms _ _).mp hc').2 hcle)
      a sign z hz
  have hroot : BA.atlas.raw sign ⟨band.castSucc, 0⟩ =
      liftedExp (C.background sign band l) := BA.root_eq sign
  have hchild : ∀ c' : ℝ, BA.atlas.raw sign (PacketLabel.child band 0 c') = (s.coef c').fn sign :=
    fun c' => (BA.child_raw sign c' _ (inChild_child band hp c')).trans
      (((s.coef c').tail).root_eq sign)
  let parent := fun a z (hz : z ∈ bandFringe A E a sign band) =>
    (repAtOfEq hroot (pnon a z hz).some)
  let rate := fun a z (hz : z ∈ bandFringe A E a sign band) => (lnon a z hz).some
  let child := fun a z (hz : z ∈ bandFringe A E a sign band) (c' : s.terms c) =>
    (repAtOfEq (hchild c'.1) (cnon a z hz c'.1 c'.2).some)
  let remFun := fun a z (hz : z ∈ bandFringe A E a sign band) =>
    fun x => (BA.atlas.raw sign ⟨band.castSucc, 0⟩).value (parent a z hz).representative x -
      ∑ a' : s.terms c, Complex.exp (-(a'.val : ℂ) *
        Complex.exp ((C.logarithm sign band band).value (rate a z hz).representative x)) *
          (BA.atlas.raw sign (PacketLabel.child band 0 a'.val)).value
            (child a z hz a').representative x
  let tr : PrefixTruncation BA.atlas.tree sign band 0 M :=
    ⟨c, s.lt_cutoffAbove M, s.terms c, fun a' => by rw [s.mem_terms, BA.root_children]; rfl⟩
  refine {
    truncation := tr
    truncation_terms := fun a' ha' => by
      have := ((s.mem_terms _ _).mp ha').2
      have := le_max_right 0 M
      linarith
    remainder := fun a word z => if hz : z ∈ bandFringe A E a sign band then
      complexIndependentJet word (remFun a z hz) ((A.test a).input z) else 0
    local_remainder := ?_
    estimate := ?_ }
  · intro a z point
    have hz : z ∈ bandFringe A E a sign band :=
      mem_bandFringe B ((A.test a).ownerRegion_onTail_subset
        (expBackgroundEval C D band hp hp0 l next control BA R hR W hW (A.test a) (E a)).room
        sign band .fringe point.1) ⟨(sub_le_sub_left back _).trans point.2.1,
        fun e he => point.2.2 e (hHB e he)⟩
    have _hparent := repAtOfEq_spec hroot (pnon a z hz).some
    refine ⟨((BA.atlas.raw sign ⟨band.castSucc, 0⟩).domain (parent a z hz).representative ∩
        ((C.logarithm sign band band).domain (rate a z hz).representative ∩
          ⋂ a' ∈ (Finset.univ : Finset (s.terms c)),
            (BA.atlas.raw sign (PacketLabel.child band 0 a'.val)).domain
              (child a z hz a').representative)),
      (parent a z hz).representative, fun a' => (child a z hz a').representative,
      (rate a z hz).representative, ?_, ?_, Set.inter_subset_left, ?_, fun a' => ⟨?_, ?_⟩,
      ?_, ?_, fun word => by simp only [hz, dite_true]; rfl⟩
    · refine ((BA.atlas.raw sign _).domain_open _).inter
        (((C.logarithm sign band band).domain_open _).inter (isOpen_biInter_finset fun a' _ =>
          (BA.atlas.raw sign _).domain_open _))
    · refine ⟨(parent a z hz).contains, (rate a z hz).contains, Set.mem_iInter₂.mpr fun a' _ =>
        (child a z hz a').contains⟩
    · exact (parent a z hz).same_lift
    · intro y hy
      exact Set.mem_iInter₂.mp hy.2.2 a' (Finset.mem_univ _)
    · rw [(child a z hz a').same_lift]
      exact ((expBackgroundEval C D band hp hp0 l next control BA R hR W hW (A.test a) (E a)).lift sign
        ⟨band.val + 1, hp⟩ (childPrefix band a'.val)).symm
    · intro y hy
      exact hy.2.1
    · exact (rate a z hz).same_lift
  · intro a word hw z point
    have hz : z ∈ bandFringe A E a sign band :=
      mem_bandFringe B ((A.test a).ownerRegion_onTail_subset
        (expBackgroundEval C D band hp hp0 l next control BA R hR W hW (A.test a) (E a)).room
        sign band .fringe point.1) ⟨(sub_le_sub_left back _).trans point.2.1,
        fun e he => point.2.2 e (hHB e he)⟩
    have hr : H.Ready (A.test a).path z.re := point.2.2
    simp only [hz, dite_true]
    have hlen : word.length ≤ wordBound R := Finset.le_sup (f := List.length) hw
    have hfun : remFun a z hz = fun y => expBackgroundGerm C band l A E a sign z y -
        ∑ c' ∈ (s.terms c).attach, bandWeight (rate a z hz) c'.1 y *
          ((s.coef c'.1).fn sign).value (cnon a z hz c'.1 c'.2).some.representative y := by
      funext y
      have h1 : expBackgroundGerm C band l A E a sign z =
          (liftedExp (C.background sign band l)).value (pnon a z hz).some.representative := by
        simp only [expBackgroundGerm, repValue, dif_pos (pnon a z hz)]
      simp only [remFun, parent, child, rate]
      rw [h1, (repAtOfEq_spec hroot (pnon a z hz).some).1, ← Finset.univ_eq_attach]
      congr 1
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [(repAtOfEq_spec (hchild a'.1) (cnon a z hz a'.1 a'.2).some).1]
      rfl
    rw [hfun]
    have hb := hbound a sign z hz (hH a _ hr) (rate a z hz)
      (fun c' hc' => (cnon a z hz c' hc').some) word hlen
    refine hb.trans ?_
    have hY0 : 0 ≤ (((A.test a).geometry.determination sign band).scale band z).re :=
      bandScale_re_nonneg A a sign band (hdom a z hz)
    set Y := (((A.test a).geometry.determination sign band).scale band z).re
    have hexp : Real.exp (-(c - seriesGap s R / 2) * Y) ≤ Real.exp (-M * Y) := by
      apply Real.exp_le_exp.mpr
      have hM : M ≤ c - seriesGap s R / 2 := by linarith [seriesGap_pos s R]
      have hdiff : 0 ≤ (c - seriesGap s R / 2 - M) * Y := mul_nonneg (by linarith) hY0
      linarith
    calc (KH ⟨sign, band, 0, M⟩ ht').choose * Real.exp (-(c - seriesGap s R / 2) * Y)
        ≤ |(KH ⟨sign, band, 0, M⟩ ht').choose| * Real.exp (-(c - seriesGap s R / 2) * Y) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
      _ ≤ K' * Real.exp (-M * Y) :=
          mul_le_mul hKt hexp (Real.exp_pos _).le ((abs_nonneg _).trans hKt)

end

end Hilbert16.OwningSymbols
