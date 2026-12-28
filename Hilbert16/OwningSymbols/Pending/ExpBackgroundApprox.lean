import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.BackstepRequests
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.ExponentialMonomial.JetBoundDef
import Hilbert16.ExponentialMonomial.Pending.JetBoundExp
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.BandApprox
import Hilbert16.OwningSymbols.ExpBackgroundDefs
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.NeedCeiling
import Hilbert16.OwningSymbols.Pending.BackgroundSeriesApprox
import Hilbert16.OwningSymbols.Pending.BandApproxCongr
import Hilbert16.OwningSymbols.Pending.BandApproxExp
import Hilbert16.OwningSymbols.Pending.BandApproxLater
import Hilbert16.OwningSymbols.Pending.BandApproxMono
import Hilbert16.OwningSymbols.Pending.BandApproxMul
import Hilbert16.OwningSymbols.Pending.BandApproxPosPart
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-!
# Band approximation of a background exponential

Source: 04-calculus.tex:101–109,141–158,315–354.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.PacketCalculus.SourceAlgebra
open Set Filter

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private def expBackground_repCast {d : ℕ} {f g : LiftedFunction Tag d} (h : f = g)
    {lift : Tag} {x : ComplexSpace d} (r : RepresentativeAt f lift x) :
    RepresentativeAt g lift x := h ▸ r

private theorem expBackground_repCast_value {d : ℕ} {f g : LiftedFunction Tag d}
    (h : f = g) {lift : Tag} {x : ComplexSpace d} (r : RepresentativeAt f lift x)
    (y : ComplexSpace d) :
    g.value (expBackground_repCast h r).representative y = f.value r.representative y := by
  cases h
  rfl

private theorem expBackground_repCast_domain {d : ℕ} {f g : LiftedFunction Tag d}
    (h : f = g) {lift : Tag} {x : ComplexSpace d} (r : RepresentativeAt f lift x)
    (y : ComplexSpace d) :
    y ∈ g.domain (expBackground_repCast h r).representative ↔ y ∈ f.domain r.representative := by
  cases h
  rfl

private theorem expBackground_repCast_jet {d : ℕ} {f g : LiftedFunction Tag d}
    (h : f = g) {lift : Tag} {x : ComplexSpace d} (r : RepresentativeAt f lift x)
    (w : List (ComplexDerivativeSlot d)) :
    complexIndependentJet w (f.value r.representative) x =
      complexIndependentJet w (g.value (expBackground_repCast h r).representative) x := by
  cases h
  rfl

private theorem expBackground_repValue_of_rep {d : ℕ} (f : LiftedFunction Tag d) (lift : Tag)
    (x : ComplexSpace d) (r : RepresentativeAt f lift x) :
    repValue f lift x =ᶠ[nhds x] f.value r.representative := by
  classical
  have hne : Nonempty (RepresentativeAt f lift x) := ⟨r⟩
  unfold repValue
  rw [dif_pos hne]
  filter_upwards [(f.domain_open hne.some.representative).mem_nhds hne.some.contains,
    (f.domain_open r.representative).mem_nhds r.contains] with y hy₁ hy₂
  exact f.overlap _ _ (hne.some.same_lift.trans r.same_lift.symm) ⟨hy₁, hy₂⟩

private theorem expBackground_repValue_const (c : ℂ) (lift : Tag)
    (x : ComplexSpace (n + k)) :
    repValue (liftedConstant Tag (n + k) c) lift x = fun _ => c := by
  have r : RepresentativeAt (liftedConstant Tag (n + k) c) lift x :=
    ⟨lift, Set.mem_univ x, rfl⟩
  unfold repValue
  rw [dif_pos ⟨r⟩]
  rfl

private theorem expBackground_child_zero_prefix (p : Fin m) (hp : p.val + 1 < m) :
    PacketLabel.child p (0 : Space p.val) 0 =
      (⟨(nextBand p hp).castSucc, (0 : Space (p.val + 1))⟩ : PacketLabel m) := by
  have coordinates : (Fin.snoc (0 : Space p.val) (0 : ℝ) : Space (p.val + 1)) = 0 := by
    funext t
    refine Fin.lastCases ?_ ?_ t
    · simp [Fin.snoc_last]
    · intro j
      simp [Fin.snoc_castSucc]
  exact congrArg (fun α : Space (p.val + 1) =>
    (⟨(nextBand p hp).castSucc, α⟩ : PacketLabel m)) coordinates

private theorem expBackground_coef_zero_fn (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : p.val + 1 < m) (l : Fin m) (sign : Bool)
    (h0 : (0 : ℝ) ∈ (backgroundSeries C D p hp l).support) :
    ((backgroundSeries C D p hp l).coef 0).fn sign =
      C.background sign (nextBand p hp) l := by
  dsimp only [backgroundSeries]
  have hmem : (0 : ℝ) ∈ (C.backgroundAtlas l).tree.children true p 0 ∪
      (C.backgroundAtlas l).tree.children false p 0 := h0
  rw [ite_eq_left hmem]
  have hfn : (backgroundCoef C D p hp l 0).fn sign =
      (C.backgroundAtlas l).raw sign
        ⟨(nextBand p hp).castSucc, childPrefix p 0⟩ := rfl
  rw [hfn, childPrefix_zero p]
  exact (C.background_raw_identity sign (nextBand p hp) l).symm

private theorem expBackground_coef_zero_absent_fn (C : PacketCore Tag F n b)
    (D : PacketData C) (p : Fin m) (hp : p.val + 1 < m) (l : Fin m) (sign : Bool)
    (h0 : (0 : ℝ) ∉ (backgroundSeries C D p hp l).support) :
    ((backgroundSeries C D p hp l).coef 0).fn sign = liftedConstant Tag (n + k) 0 := by
  dsimp only [backgroundSeries]
  have hmem : (0 : ℝ) ∉ (C.backgroundAtlas l).tree.children true p 0 ∪
      (C.backgroundAtlas l).tree.children false p 0 := h0
  rw [if_neg hmem]
  rfl

private theorem expBackground_background_zero (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : p.val + 1 < m) (l : Fin m) (sign : Bool)
    (h0 : (0 : ℝ) ∉ (backgroundSeries C D p hp l).support)
    {lift : Tag} {x y : ComplexSpace (n + k)}
    (r : RepresentativeAt (C.background sign (nextBand p hp) l) lift x)
    (hy : y ∈ (C.background sign (nextBand p hp) l).domain r.representative) :
    (C.background sign (nextBand p hp) l).value r.representative y = 0 := by
  have hnot : (0 : ℝ) ∉ (C.backgroundAtlas l).tree.children sign p 0 := by
    intro hchild
    apply h0
    cases sign with
    | true => exact Set.mem_union_left _ hchild
    | false => exact Set.mem_union_right _ hchild
  have hbg : C.background sign (nextBand p hp) l =
      (C.backgroundAtlas l).raw sign (PacketLabel.child p (0 : Space p.val) 0) :=
    (C.background_raw_identity sign (nextBand p hp) l).trans
      (congrArg ((C.backgroundAtlas l).raw sign)
        (expBackground_child_zero_prefix p hp).symm)
  let rr := expBackground_repCast hbg r
  have hy' : y ∈ ((C.backgroundAtlas l).raw sign
      (PacketLabel.child p (0 : Space p.val) 0)).domain rr.representative :=
    (expBackground_repCast_domain hbg r y).mpr hy
  rw [← expBackground_repCast_value hbg r y]
  exact (C.backgroundAtlas l).absent_raw sign p 0 0 hnot rr.representative y hy'

private theorem expBackground_backgroundSeries_repComplete (C : PacketCore Tag F n b)
    (D : PacketData C) (p : Fin m) (hp : p.val + 1 < m) (l : Fin m) :
    (backgroundSeries C D p hp l).RepComplete := by
  intro a ha sign lift x
  unfold backgroundSeries at ha
  simp only [backgroundSeries, ha, ↓reduceIte]
  change Nonempty (RepresentativeAt (liftedConstant Tag (n + k) 0) lift x)
  exact ⟨⟨lift, Set.mem_univ x, rfl⟩⟩

private theorem expBackground_posPart_repComplete {C : PacketCore Tag F n b}
    {D : PacketData C} {p : Fin m} {hp : p.val + 1 < m} {s : TailSeries C D p hp}
    (hs : s.RepComplete) : s.posPart.RepComplete := by
  intro a ha sign lift x
  by_cases hzero : a = 0
  · subst a
    change Nonempty (RepresentativeAt ((s.posPart.coef 0).fn sign) lift x)
    simpa [TailSeries.posPart] using
      (show Nonempty (RepresentativeAt ((CoefTail.zero C D (nextBand p hp)
        (childPrefix p 0)).fn sign) lift x) from by
          change Nonempty (RepresentativeAt (liftedConstant Tag (n + k) 0) lift x)
          exact ⟨⟨lift, Set.mem_univ x, rfl⟩⟩)
  · have ha' : a ∉ s.support := by
      intro h
      exact ha ⟨h, hzero⟩
    simpa [TailSeries.posPart, hzero] using hs a ha' sign lift x

private theorem expBackground_JetBound_of_eventuallyEq {f g : ComplexSpace (n + k) → ℂ}
    {x : ComplexSpace (n + k)} {N : ℕ} {M : ℝ}
    (hfg : f =ᶠ[nhds x] g) (hg : JetBound g x N M) : JetBound f x N M := by
  intro w hw
  rw [(Hilbert16.Blueprint.complexIndependentJet_eventuallyEq hfg w).self_of_nhds]
  exact hg w hw

private def expBackground_jetConst {C : PacketCore Tag F n b}
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ a, PacketEvaluation C (A.test a)}
    (B : DifferentiatedPacketBounds A E) (N : ℕ) : ℝ :=
  let M := max 1 (Classical.choose B.background_jets)
  (N.factorial : ℝ) * M ^ N * Real.exp M

private theorem expBackground_jetBound {C : PacketCore Tag F n b}
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ a, PacketEvaluation C (A.test a)}
    (B : DifferentiatedPacketBounds A E) (N : ℕ)
    (hNW : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → w ∈ W.derivatives)
    (a : ι) (sign : Bool) (j l : Fin m) (z : ℂ)
    (hz : z ∈ ((A.test a).geometry.room sign j).domain)
    (hzBelow : z ∈ ((A.test a).geometry.room sign j).belowSide)
    (hr : B.threshold.Ready (A.test a).path z.re)
    (r : RepresentativeAt (liftedExp (C.background sign j l))
      ((E a).lift sign j) ((A.test a).input z)) :
    JetBound ((liftedExp (C.background sign j l)).value r.representative)
      ((A.test a).input z) N (expBackground_jetConst B N) := by
  let g := C.background sign j l
  let M := max 1 (Classical.choose B.background_jets)
  let x := (A.test a).input z
  let hbgRep : RepresentativeAt g ((E a).lift sign j) x :=
    ⟨r.representative, r.contains, r.same_lift⟩
  obtain ⟨U, r₀, hU, hzU, htag, hloc⟩ := (E a).background sign j l |>.locally_represented z hz
  have hlocAt := hloc z ⟨hzU, hz⟩
  have hx₀ : x ∈ g.domain r₀ := hlocAt.1
  have htag₀ : g.tag r₀ = (E a).lift sign j := htag.trans ((E a).background_lift sign j l)
  let r₀' : RepresentativeAt g ((E a).lift sign j) x := ⟨r₀, hx₀, htag₀⟩
  have hbgJet : JetBound (g.value hbgRep.representative) x N M := by
    intro w hw
    have hEq : ((E a).background sign j l).jet w z =
        complexIndependentJet w (g.value hbgRep.representative) x := by
      calc
        ((E a).background sign j l).jet w z =
            complexIndependentJet w (g.value r₀'.representative) x := hlocAt.2 w
        _ = complexIndependentJet w (g.value hbgRep.representative) x :=
          representative_jet_eq g r₀' hbgRep w
    calc
      ‖complexIndependentJet w (g.value hbgRep.representative) x‖ =
          ‖((E a).background sign j l).jet w z‖ := by rw [← hEq]
      _ ≤ Classical.choose B.background_jets :=
        (Classical.choose_spec B.background_jets) a sign j l w (hNW w hw) z hzBelow hr
      _ ≤ M := le_max_right _ _
  have hExp := jetBound_exp (g.domain_open hbgRep.representative) (g.smooth hbgRep.representative)
    hbgRep.contains (le_max_left 1 (Classical.choose B.background_jets)) hbgJet
  have hval : ‖g.value hbgRep.representative x‖ ≤ M := by
    have h := hbgJet [] (by simp)
    simpa only [complexIndependentJet] using h
  have hExpNorm : ‖Complex.exp (g.value hbgRep.representative x)‖ ≤ Real.exp M := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr
      ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hval))
  have hfac : 0 ≤ (N.factorial : ℝ) * M ^ N := by positivity
  have hBound : JetBound (fun y => Complex.exp (g.value hbgRep.representative y)) x N
      ((N.factorial : ℝ) * M ^ N * Real.exp M) :=
    JetBound.mono (mul_le_mul_of_nonneg_left hExpNorm hfac) hExp
  dsimp [hbgRep] at hBound
  simpa [liftedExp, expBackground_jetConst, M, g] using hBound

private theorem expBackground_background_repAt {C : PacketCore Tag F n b}
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ a, PacketEvaluation C (A.test a)}
    (a : ι) (sign : Bool) (j l : Fin m) (z : ℂ)
    (hz : z ∈ ((A.test a).geometry.room sign j).domain) :
    Nonempty (RepresentativeAt (C.background sign j l) ((E a).lift sign j)
      ((A.test a).input z)) := by
  obtain ⟨_, r, _, hzW, htag, hloc⟩ := (E a).background sign j l |>.locally_represented z hz
  exact ⟨⟨r, (hloc z ⟨hzW, hz⟩).1, htag.trans ((E a).background_lift sign j l)⟩⟩

private theorem expBackground_coefAgree_refl {C : PacketCore Tag F n b} {D : PacketData C}
    {p : Fin m} {hp : p.val + 1 < m} (s : TailSeries C D p hp) (c : ℝ) :
    s.CoefAgree s c :=
  ⟨fun _ _ => Iff.rfl, fun _ _ _ _ _ _ =>
    ⟨fun r => ⟨r, Filter.EventuallyEq.rfl⟩, fun r => ⟨r, Filter.EventuallyEq.rfl⟩⟩⟩

private theorem expBackground_terms_empty_of_nonpos {C : PacketCore Tag F n b}
    {D : PacketData C} {p : Fin m} {hp : p.val + 1 < m}
    (s : TailSeries C D p hp) {c : ℝ} (hc : c ≤ 0) : s.terms c = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  rw [TailSeries.mem_terms] at ha
  have hnn := s.nonneg a ha.1
  linarith

section

variable (C : PacketCore Tag F n b) (D : PacketData C) (p : Fin m) (hp : p.val + 1 < m)
  (hp0 : 0 < p.val) (l : Fin m) (next : CoefTail C D (nextBand p hp) 0)
  (control : ExpBackgroundProductControl C D p hp l next)

/- Proof sketch. Near the input point of a fringe point of band `p`,
`e^{b_{l,p}} = e^{b_{l,p+1}} · exp(b_{l,p} - b_{l,p+1})` on the chosen representatives (the
background of band `p + 1` is the zero-prefix child of band `p`, `C.background_raw_identity`).
Pick the factor losses as in the step of `stageZ_bandApprox` (SymbolApprox.lean): with
`δ` the lower bound of the positive part's support, exp loss `η₁ = min (ε/(6(P+1))) (c/2, δ/2)`
with `P = expTerms`, product loss `ε/3`. Background: `hB` (the statement of `backgroundSeries_approx`) at the base loss,
then `BandApprox.posPart` (minus the zero coefficient, i.e. the next-band background germ),
`BandApprox.exp`. Later factor: `bandApprox_later next` with `hnext`, representatives by the
fringe overlap and the background coverage at band `p + 1`, growth from the bounded background
(`ExponentialMonomial.norm_band_background_le`, jets via `JetBoundConst`). Then
`BandApprox.mul` and `BandApprox.congr` with the germ identity; `need` is that of
`hB` at the base loss. -/
/-- The background exponential is approximated by its band series for every cutoff up to one
above a requested band-`p` budget, with any prescribed loss once the side weight pays the
growth of the background children. Source: 04-calculus.tex:101–109,141–158,315–354. The finite order and retained gaps stay fixed on a longer
backward interval, 03-separation.tex:1380–1392 and 04-calculus.tex:46–77,288–313. -/
theorem expBackgroundApprox_exists
    (hB : type_of% (backgroundSeries_approx_items C D p hp l)) (hnext : next.fn = fun sign => liftedExp (C.background sign (nextBand p hp) l)) :
    ∀ ε : ℝ, 0 < ε → ∃ need : PacketRequest m n k b → ℝ → ℝ,
      (∀ (R : PacketRequest m n k b) (W K : ℝ), need (R.raiseSideWeight W) K = need R K) ∧
      (∀ (R : PacketRequest m n k b) c (hc : R.backstep ≤ c) K,
        need (R.withBackstep c hc) K = need R K) ∧
      (NeedBeforeCeiling need ∧
      ∀ (R : PacketRequest m n k b), PrefixTailRequest p 0 R → TailUsesGuarded R →
        ∀ (W : PacketRequest m n k b), (symbolDemand C p hp R).Refines W →
        ∀ (ι : Type) (A : ControlledPacketTests F b W ι)
          (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E) (K : ℝ),
          PacketLabelGrowth A E (symbolDemand C p hp R) K → need R K ≤ R.minimumSideWeight →
          ∀ t ∈ bandTransitions p R,
            BandApprox A E (expBackgroundGerm C p l A E) (expBackgroundSeries C D p hp l next control)
              (wordBound R) ε (t.budget + 1)) := by
  classical
  intro ε hε
  let s := backgroundSeries C D p hp l
  let sPos := s.posPart
  let hsPos : sPos.Positive := TailSeries.posPart_positive s
  let δ := (sPos.exists_lower hsPos).choose
  have hδ : 0 < δ := (sPos.exists_lower hsPos).choose_spec.1
  let ηbase : TransitionRequest m → ℝ := fun t =>
    if hc : 0 < t.budget + 1 then
      min (ε / (6 * ((sPos.expTerms hsPos (t.budget + 1) : ℝ) + 1)))
        (min ((t.budget + 1) / 2) (δ / 2))
    else min (ε / 6) (δ / 2)
  have hηbase : ∀ t, 0 < ηbase t := by
    intro t
    by_cases hc : 0 < t.budget + 1
    · simp only [ηbase, dif_pos hc]
      apply lt_min
      · exact div_pos hε (by positivity)
      · exact lt_min (by positivity) (half_pos hδ)
    · simp only [ηbase, dif_neg hc]
      exact lt_min (by positivity) (half_pos hδ)
  let needT : TransitionRequest m → PacketRequest m n k b → ℝ → ℝ := fun t R K =>
    ((hB (ηbase t) (hηbase t)).choose R K)
  have hneedT : ∀ t (R : PacketRequest m n k b) (W K : ℝ),
      needT t (R.raiseSideWeight W) K = needT t R K := by
    intro t R W K
    exact (hB (ηbase t) (hηbase t)).choose_spec.1 R W K
  let need : PacketRequest m n k b → ℝ → ℝ := fun R K =>
    ((bandTransitions p R).map fun t => needT t R K).foldr max 0
  have hneed : ∀ (R : PacketRequest m n k b) (W K : ℝ),
      need (R.raiseSideWeight W) K = need R K := by
    intro R W K
    change ((bandTransitions p (R.raiseSideWeight W)).map
        (fun t => needT t (R.raiseSideWeight W) K)).foldr max 0 =
      ((bandTransitions p R).map (fun t => needT t R K)).foldr max 0
    rw [show bandTransitions p (R.raiseSideWeight W) = bandTransitions p R from rfl]
    apply congrArg (fun xs : List ℝ => xs.foldr max 0)
    apply List.map_congr_left
    intro t ht
    exact hneedT t R W K
  refine ⟨need, hneed, ?_, ?_, ?_⟩
  · intro R c hc K
    change ((bandTransitions p R).map (fun t => needT t (R.withBackstep c hc) K)).foldr max 0 =
      ((bandTransitions p R).map (fun t => needT t R K)).foldr max 0
    apply congrArg (fun xs : List ℝ => xs.foldr max 0)
    exact List.map_congr_left fun t _ => (hB (ηbase t) (hηbase t)).choose_spec.2.1 R c hc K
  · intro R R' h K
    change ((bandTransitions p R).map (fun t => needT t R K)).foldr max 0 =
      ((bandTransitions p R').map (fun t => needT t R' K)).foldr max 0
    have ht : bandTransitions p R' = bandTransitions p R := by
      unfold bandTransitions
      rw [h.transitions]
    rw [ht]
    apply congrArg (fun xs : List ℝ => xs.foldr max 0)
    exact List.map_congr_left fun t _ => (hB (ηbase t) (hηbase t)).choose_spec.2.2.1 R R' h K
  intro R hR hGuard W hW ι A E B K hK hside t ht
  let N := wordBound R
  let cutoff := t.budget + 1
  have hNW1 : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N + 1 →
      w ∈ W.derivatives := by
    intro w hw
    exact hW.2.2.1 (mem_jetWords.mpr hw)
  have hNW : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
      w ∈ W.derivatives := by
    intro w hw
    exact hNW1 w (by omega)
  have hneedTside : needT t R K ≤ R.minimumSideWeight := by
    have hmem : needT t R K ∈ (bandTransitions p R).map (fun t => needT t R K) :=
      List.mem_map.mpr ⟨t, ht, rfl⟩
    have hfold : needT t R K ≤ need R K := by
      change needT t R K ≤ ((bandTransitions p R).map (fun t => needT t R K)).foldr max 0
      exact le_foldr_max_zero _ _ hmem
    exact hfold.trans hside
  let hBase := hB (ηbase t) (hηbase t)
  have hBapp : BandApprox A E
      (fun a sign z => repValue ((C.backgroundAtlas l).raw sign ⟨p.castSucc, 0⟩)
        ((E a).lift sign p) ((A.test a).input z)) s (N + 1) (ηbase t) cutoff :=
    hBase.choose_spec.2.2.2 R W hW ι A E B K hK hneedTside t ht
  have hbgComplete : s.RepComplete := by
    exact expBackground_backgroundSeries_repComplete C D p hp l
  by_cases hc : cutoff ≤ 0
  · have hcut0 : cutoff ≤ 0 := hc
    have hSeriesNonneg : ∀ a ∈ (expBackgroundSeries C D p hp l next control).support, 0 ≤ a :=
      (expBackgroundSeries C D p hp l next control).nonneg
    have hGnonneg : 0 ≤ expBackground_jetConst B N := by
      unfold expBackground_jetConst
      positivity
    refine ⟨?smooth, ?reps, ?coef_growth, ?approx⟩
    · intro a sign z hz
      have hzdom : z ∈ ((A.test a).geometry.room sign p).domain :=
        BandRoom.belowSide_subset_domain _ (BandRoom.fringe_subset_belowSide _ hz.1)
      obtain ⟨rbg⟩ := expBackground_background_repAt a sign p l z hzdom
      let rExp : RepresentativeAt (liftedExp (C.background sign p l))
          ((E a).lift sign p) ((A.test a).input z) :=
        ⟨rbg.representative, rbg.contains, rbg.same_lift⟩
      have hEq := expBackground_repValue_of_rep (liftedExp (C.background sign p l))
        ((E a).lift sign p) ((A.test a).input z) rExp
      obtain ⟨V, hV, hEqV⟩ := hEq.exists_mem
      obtain ⟨U, hUV, hU, hxU⟩ := mem_nhds_iff.mp hV
      refine ⟨U ∩ (liftedExp (C.background sign p l)).domain rExp.representative,
        hU.inter ((liftedExp (C.background sign p l)).domain_open _),
        ⟨hxU, rExp.contains⟩, ?_⟩
      refine ((liftedExp (C.background sign p l)).smooth rExp.representative).mono
        Set.inter_subset_right |>.congr ?_
      intro y hy
      exact hEqV (hUV hy.1)
    · intro a ha hlt
      have hnn := hSeriesNonneg a ha
      linarith
    · intro a ha hlt
      have hnn := hSeriesNonneg a ha
      linarith
    · intro c₀ hc₀
      have hc₀nonpos : c₀ ≤ 0 := hc₀.trans hcut0
      refine ⟨expBackground_jetConst B N, B.threshold, B.threshold_expressions, ?_⟩
      intro a sign z hz hr ρ reps
      have hterms := expBackground_terms_empty_of_nonpos
        (expBackgroundSeries C D p hp l next control) hc₀nonpos
      have hsum : ∀ y, (∑ c' ∈ ((expBackgroundSeries C D p hp l next control).terms c₀).attach,
          bandWeight ρ c'.1 y * (((expBackgroundSeries C D p hp l next control).coef c'.1).fn sign).value
            (reps c'.1 c'.2).representative y) = 0 := by
        intro y
        refine Finset.sum_eq_zero ?_
        intro c' _hc
        exfalso
        have hmem : c'.1 ∈ (expBackgroundSeries C D p hp l next control).terms c₀ := c'.2
        have hnot : c'.1 ∉ (expBackgroundSeries C D p hp l next control).terms c₀ := by
          simpa [hterms]
        exact hnot hmem
      have hfun : (fun y => expBackgroundGerm C p l A E a sign z y -
          ∑ c' ∈ ((expBackgroundSeries C D p hp l next control).terms c₀).attach,
            bandWeight ρ c'.1 y * (((expBackgroundSeries C D p hp l next control).coef c'.1).fn sign).value
              (reps c'.1 c'.2).representative y) =
          expBackgroundGerm C p l A E a sign z := by
        funext y
        rw [hsum y]
        simp
      rw [hfun]
      have hzdom : z ∈ ((A.test a).geometry.room sign p).domain :=
        BandRoom.belowSide_subset_domain _ (BandRoom.fringe_subset_belowSide _ hz.1)
      have hzBelow : z ∈ ((A.test a).geometry.room sign p).belowSide :=
        BandRoom.fringe_subset_belowSide _ hz.1
      obtain ⟨rbg⟩ := expBackground_background_repAt a sign p l z hzdom
      let rExp : RepresentativeAt (liftedExp (C.background sign p l))
          ((E a).lift sign p) ((A.test a).input z) :=
        ⟨rbg.representative, rbg.contains, rbg.same_lift⟩
      have hRepBound := expBackground_jetBound B N hNW a sign p l z hzdom hzBelow hr rExp
      have hGermBound : JetBound (expBackgroundGerm C p l A E a sign z)
          ((A.test a).input z) N (expBackground_jetConst B N) := by
        apply expBackground_JetBound_of_eventuallyEq
          (expBackground_repValue_of_rep (liftedExp (C.background sign p l))
            ((E a).lift sign p) ((A.test a).input z) rExp)
        simpa [expBackgroundGerm] using hRepBound
      have hY : 0 ≤ (((A.test a).geometry.determination sign p).scale p z).re :=
        ((A.test a).geometry.scale_re_positive le_rfl hzdom).le
      have hRate : 0 ≤ -(c₀ - ε) := by linarith
      have hExpOne : 1 ≤ Real.exp (-(c₀ - ε) *
          (((A.test a).geometry.determination sign p).scale p z).re) :=
        Real.one_le_exp (mul_nonneg hRate hY)
      intro w hw
      calc
        ‖complexIndependentJet w (expBackgroundGerm C p l A E a sign z)
            ((A.test a).input z)‖ ≤ expBackground_jetConst B N := hGermBound w hw
        _ = expBackground_jetConst B N * 1 := by ring
        _ ≤ expBackground_jetConst B N * Real.exp (-(c₀ - ε) *
              (((A.test a).geometry.determination sign p).scale p z).re) :=
          mul_le_mul_of_nonneg_left hExpOne hGnonneg
  · have hcPos : 0 < cutoff := lt_of_not_ge hc
    let posGerm : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ :=
      fun a sign z y =>
        repValue ((C.backgroundAtlas l).raw sign ⟨p.castSucc, 0⟩)
          ((E a).lift sign p) ((A.test a).input z) y -
        repValue ((s.coef 0).fn sign) ((E a).lift sign (nextBand p hp))
          ((A.test a).input z) y
    have hηbaseEq : ηbase t =
        min (ε / (6 * ((sPos.expTerms hsPos cutoff : ℝ) + 1)))
          (min (cutoff / 2) (δ / 2)) := by
      simp [ηbase, cutoff, hcPos]
    have hPos : BandApprox A E posGerm sPos (N + 1) (ηbase t) cutoff :=
      hBapp.posPart hbgComplete hcPos
    have hEtaCutHalf : ηbase t ≤ cutoff / 2 := by
      rw [hηbaseEq]
      exact (min_le_right _ _).trans (min_le_left _ _)
    have hEtaDeltaHalf : ηbase t ≤ δ / 2 := by
      rw [hηbaseEq]
      exact (min_le_right _ _).trans (min_le_right _ _)
    have hEtaCut : ηbase t < cutoff := lt_of_le_of_lt hEtaCutHalf (half_lt_self hcPos)
    have hEtaDelta : ηbase t < δ := lt_of_le_of_lt hEtaDeltaHalf (half_lt_self hδ)
    let P : ℝ := (sPos.expTerms hsPos cutoff : ℝ)
    have hPnonneg : 0 ≤ P := by positivity
    have hEtaP : ηbase t ≤ ε / (6 * (P + 1)) := by
      rw [hηbaseEq]
      dsimp [P]
      exact min_le_left _ _
    have hPeta : P * ηbase t ≤ ε / 6 := by
      calc
        P * ηbase t ≤ (P + 1) * (ε / (6 * (P + 1))) :=
          mul_le_mul (by linarith) hEtaP (hηbase t).le (by positivity)
        _ = ε / 6 := by field_simp
    have hExpLoss : P * ηbase t + ε / 6 ≤ ε / 3 := by linarith
    have hPosComplete : sPos.RepComplete :=
      expBackground_posPart_repComplete
        (expBackground_backgroundSeries_repComplete C D p hp l)
    have hExp := BandApprox.exp (TailSeries.posPart_positive s) hPos B hNW1 hPosComplete
      (hηbase t).le (by positivity : (0 : ℝ) < ε / 6) hEtaCut hEtaDelta
      (expBackgroundPowerControl C D p hp l)
    have hExpApprox := hExp.mono le_rfl hExpLoss le_rfl
    have hreps : ∀ a sign z, z ∈ bandFringe A E a sign p →
        Nonempty (RepresentativeAt (next.fn sign) ((E a).lift sign (nextBand p hp))
          ((A.test a).input z)) := by
      intro a sign z hz
      have hzNext := (A.test a).geometry.fringe_overlap sign p hp hz.1
      obtain ⟨rbg⟩ := expBackground_background_repAt a sign (nextBand p hp) l z hzNext
      let rExp : RepresentativeAt (liftedExp (C.background sign (nextBand p hp) l))
          ((E a).lift sign (nextBand p hp)) ((A.test a).input z) :=
        ⟨rbg.representative, rbg.contains, rbg.same_lift⟩
      exact ⟨expBackground_repCast (congrFun hnext sign).symm rExp⟩
    have hLaterGrowth : ∃ (G : ℝ) (H : RateThreshold m), FamilyThreshold A H ∧
        ∀ a sign z, z ∈ bandFringe A E a sign p →
          H.Ready (A.test a).path z.re →
          ∀ r : RepresentativeAt (next.fn sign) ((E a).lift sign (nextBand p hp))
            ((A.test a).input z),
            JetBound ((next.fn sign).value r.representative) ((A.test a).input z) (N + 1)
              (G * Real.exp
                ((ε / 3) * (((A.test a).geometry.determination sign p).scale p z).re)) := by
      refine ⟨expBackground_jetConst B (N + 1), B.threshold, B.threshold_expressions, ?_⟩
      intro a sign z hz hr r
      have hzNext := (A.test a).geometry.fringe_overlap sign p hp hz.1
      have hzNextBelow := fringe_subset_next_belowSide (A.test a).geometry hp hz.1
      let rExp : RepresentativeAt (liftedExp (C.background sign (nextBand p hp) l))
          ((E a).lift sign (nextBand p hp)) ((A.test a).input z) :=
        expBackground_repCast (congrFun hnext sign) r
      have hBaseBound := expBackground_jetBound B (N + 1) hNW1 a sign (nextBand p hp) l z
        hzNext hzNextBelow.1 hr rExp
      have hGnonneg : 0 ≤ expBackground_jetConst B (N + 1) := by
        unfold expBackground_jetConst
        positivity
      have hY : 0 ≤ (((A.test a).geometry.determination sign p).scale p z).re :=
        ((A.test a).geometry.scale_re_positive le_rfl hz.1.1).le
      have hExpOne : 1 ≤ Real.exp ((ε / 3) *
          (((A.test a).geometry.determination sign p).scale p z).re) :=
        Real.one_le_exp (mul_nonneg (by positivity) hY)
      intro w hw
      have hEq : complexIndependentJet w ((next.fn sign).value r.representative)
          ((A.test a).input z) =
          complexIndependentJet w
            ((liftedExp (C.background sign (nextBand p hp) l)).value rExp.representative)
          ((A.test a).input z) := expBackground_repCast_jet (congrFun hnext sign) r w
      rw [hEq]
      calc
        ‖complexIndependentJet w
            ((liftedExp (C.background sign (nextBand p hp) l)).value rExp.representative)
            ((A.test a).input z)‖ ≤ expBackground_jetConst B (N + 1) := hBaseBound w hw
        _ = expBackground_jetConst B (N + 1) * 1 := by ring
        _ ≤ expBackground_jetConst B (N + 1) * Real.exp ((ε / 3) *
              (((A.test a).geometry.determination sign p).scale p z).re) :=
          mul_le_mul_of_nonneg_left hExpOne hGnonneg
    have hLater := bandApprox_later (N := N + 1) (η := ε / 3) (c := cutoff) next
      (by positivity : (0 : ℝ) ≤ ε / 3) hreps hLaterGrowth
    have hMul := hLater.mul hExpApprox B hNW1 (by positivity) (by positivity)
      (by positivity : (0 : ℝ) < ε / 3) (by linarith : 0 ≤ cutoff) control
    have hGerm : ∀ a sign z, z ∈ bandFringe A E a sign p →
        expBackgroundGerm C p l A E a sign z =ᶠ[nhds ((A.test a).input z)]
          (fun y => repValue (next.fn sign) ((E a).lift sign (nextBand p hp))
            ((A.test a).input z) y * Complex.exp (posGerm a sign z y)) := by
      intro a sign z hz
      let x := (A.test a).input z
      let liftP := (E a).lift sign p
      let liftNext := (E a).lift sign (nextBand p hp)
      have hzPdom : z ∈ ((A.test a).geometry.room sign p).domain :=
        BandRoom.belowSide_subset_domain _ (BandRoom.fringe_subset_belowSide _ hz.1)
      have hzNext : z ∈ ((A.test a).geometry.room sign (nextBand p hp)).domain :=
        (A.test a).geometry.fringe_overlap sign p hp hz.1
      obtain ⟨rP⟩ := expBackground_background_repAt a sign p l z hzPdom
      obtain ⟨rNext⟩ := expBackground_background_repAt a sign (nextBand p hp) l z hzNext
      let rExpP : RepresentativeAt (liftedExp (C.background sign p l)) liftP x :=
        ⟨rP.representative, rP.contains, rP.same_lift⟩
      let rExpNext : RepresentativeAt (liftedExp (C.background sign (nextBand p hp) l)) liftNext x :=
        ⟨rNext.representative, rNext.contains, rNext.same_lift⟩
      have hTarget : expBackgroundGerm C p l A E a sign z =ᶠ[nhds x]
          fun y => Complex.exp ((C.background sign p l).value rP.representative y) := by
        change repValue (liftedExp (C.background sign p l)) liftP x =ᶠ[nhds x] _
        exact (expBackground_repValue_of_rep (liftedExp (C.background sign p l)) liftP x rExpP).trans
          (Filter.EventuallyEq.of_eq (by funext y; rfl))
      let rawP := (C.backgroundAtlas l).raw sign ⟨p.castSucc, 0⟩
      have hrawEq : C.background sign p l = rawP := C.background_raw_identity sign p l
      let rRawP : RepresentativeAt rawP liftP x := expBackground_repCast hrawEq rP
      have hRawValue : rawP.value rRawP.representative =
          (C.background sign p l).value rP.representative := by
        funext y
        exact expBackground_repCast_value hrawEq rP y
      have hRawGerm : repValue rawP liftP x =ᶠ[nhds x]
          fun y => (C.background sign p l).value rP.representative y :=
        (expBackground_repValue_of_rep rawP liftP x rRawP).trans
          (Filter.EventuallyEq.of_eq hRawValue)
      let coef0 := (s.coef 0).fn sign
      have hCoefGerm : repValue coef0 liftNext x =ᶠ[nhds x]
          fun y => (C.background sign (nextBand p hp) l).value rNext.representative y := by
        by_cases hzero : (0 : ℝ) ∈ s.support
        · have hcoefFn := expBackground_coef_zero_fn C D p hp l sign hzero
          let rCoef : RepresentativeAt coef0 liftNext x := expBackground_repCast hcoefFn.symm rNext
          have hCoefValue : coef0.value rCoef.representative =
              (C.background sign (nextBand p hp) l).value rNext.representative := by
            funext y
            exact expBackground_repCast_value hcoefFn.symm rNext y
          exact (expBackground_repValue_of_rep coef0 liftNext x rCoef).trans
            (Filter.EventuallyEq.of_eq hCoefValue)
        · have hcoefFn := expBackground_coef_zero_absent_fn C D p hp l sign hzero
          have hConst : repValue coef0 liftNext x = fun _ => 0 := by
            change repValue (((backgroundSeries C D p hp l).coef 0).fn sign) liftNext x = _
            rw [hcoefFn]
            exact expBackground_repValue_const 0 liftNext x
          filter_upwards [((C.background sign (nextBand p hp) l).domain_open
            rNext.representative).mem_nhds rNext.contains] with y hy
          rw [hConst]
          exact (expBackground_background_zero C D p hp l sign hzero rNext hy).symm
      have hPosGerm : posGerm a sign z =ᶠ[nhds x]
          fun y => (C.background sign p l).value rP.representative y -
            (C.background sign (nextBand p hp) l).value rNext.representative y := by
        filter_upwards [hRawGerm, hCoefGerm] with y hraw hcoef
        change repValue rawP liftP x y - repValue coef0 liftNext x y = _
        rw [hraw, hcoef]
      let hNextRep : RepresentativeAt (next.fn sign) liftNext x :=
        expBackground_repCast (congrFun hnext sign).symm rExpNext
      have hNextGerm : repValue (next.fn sign) liftNext x =ᶠ[nhds x]
          fun y => Complex.exp ((C.background sign (nextBand p hp) l).value rNext.representative y) := by
        have hNextValue : (next.fn sign).value hNextRep.representative =
            fun y => Complex.exp ((C.background sign (nextBand p hp) l).value rNext.representative y) := by
          funext y
          calc
            (next.fn sign).value hNextRep.representative y =
                (liftedExp (C.background sign (nextBand p hp) l)).value rExpNext.representative y := by
                  simpa [hNextRep] using expBackground_repCast_value
                    (congrFun hnext sign).symm rExpNext y
            _ = Complex.exp ((C.background sign (nextBand p hp) l).value rNext.representative y) := rfl
        exact (expBackground_repValue_of_rep (next.fn sign) liftNext x hNextRep).trans
          (Filter.EventuallyEq.of_eq hNextValue)
      have hPosExp : (fun y => Complex.exp (posGerm a sign z y)) =ᶠ[nhds x]
          fun y => Complex.exp ((C.background sign p l).value rP.representative y -
            (C.background sign (nextBand p hp) l).value rNext.representative y) := by
        filter_upwards [hPosGerm] with y hy
        rw [hy]
      filter_upwards [hTarget, hNextGerm, hPosExp] with y hT hN hE
      rw [hT, hN, hE]
      calc
        Complex.exp ((C.background sign p l).value rP.representative y) =
            Complex.exp ((C.background sign (nextBand p hp) l).value rNext.representative y +
              ((C.background sign p l).value rP.representative y -
                (C.background sign (nextBand p hp) l).value rNext.representative y)) := by
          congr 1 <;> ring
        _ = Complex.exp ((C.background sign (nextBand p hp) l).value rNext.representative y) *
              Complex.exp ((C.background sign p l).value rP.representative y -
                (C.background sign (nextBand p hp) l).value rNext.representative y) := by
          rw [Complex.exp_add]
    have hMul' := hMul.congr hGerm (expBackground_coefAgree_refl _ cutoff)
    exact hMul'.mono (by dsimp [N]; omega) (by linarith) le_rfl

end

end Hilbert16.OwningSymbols
