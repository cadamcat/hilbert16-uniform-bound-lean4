import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.BackstepRequests
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.JetBoundDef
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.BandApprox
import Hilbert16.OwningSymbols.NeedCeiling
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.MonomialFormula
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.Pending.NextPhaseFringeMargin
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.Separation.CollarDefects
/-!
# Band approximation of a current background

Source: 03-separation.tex:132–147; 04-calculus.tex:141–158.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.PacketCalculus.SourceAlgebra
open Classical Set Filter
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem foldr_max_zero_nonneg (l : List ℝ) : 0 ≤ l.foldr max 0 := by
  induction l with
  | nil => simp
  | cons _ l ih =>
    simp only [List.foldr_cons]
    exact le_max_of_le_right ih

private theorem complexIndependentJet_zero {d : ℕ}
    (w : List (ComplexDerivativeSlot d)) (x : ComplexSpace d) :
    complexIndependentJet w (fun _ => (0 : ℂ)) x = 0 := by
  cases w with
  | nil => rfl
  | cons slot rest =>
    exact complexIndependentJet_const (slot :: rest) 0 x (List.cons_ne_nil slot rest)

private def representative_cast {d : ℕ} {g g' : LiftedFunction Tag d}
    (h : g = g') {lift : Tag} {x : ComplexSpace d}
    (r : RepresentativeAt g lift x) : RepresentativeAt g' lift x :=
  Eq.mp (congrArg (fun f => RepresentativeAt f lift x) h) r

private theorem representative_cast_value {d : ℕ} {g g' : LiftedFunction Tag d}
    (h : g = g') {lift : Tag} {x : ComplexSpace d}
    (r : RepresentativeAt g lift x) (y : ComplexSpace d) :
    g.value r.representative y =
      g'.value (representative_cast h r).representative y := by
  cases h
  rfl

private theorem representative_cast_domain {d : ℕ} {g g' : LiftedFunction Tag d}
    (h : g = g') {lift : Tag} {x : ComplexSpace d}
    (r : RepresentativeAt g lift x) (y : ComplexSpace d) :
    y ∈ g.domain r.representative ↔
      y ∈ g'.domain (representative_cast h r).representative := by
  cases h
  rfl

private theorem representative_cast_tag {d : ℕ} {g g' : LiftedFunction Tag d}
    (h : g = g') {lift : Tag} {x : ComplexSpace d}
    (r : RepresentativeAt g lift x) :
    g'.tag (representative_cast h r).representative = g.tag r.representative := by
  cases h
  rfl

private theorem representative_cast_jet {d : ℕ} {g g' : LiftedFunction Tag d}
    (h : g = g') {lift : Tag} {x : ComplexSpace d}
    (r : RepresentativeAt g lift x) (w : List (ComplexDerivativeSlot d)) :
    complexIndependentJet w (g.value r.representative) x =
      complexIndependentJet w (g'.value (representative_cast h r).representative) x := by
  cases h
  rfl

private theorem background_child_label (i : Fin m) (hi : i.val + 1 < m) (a : ℝ) :
    (⟨(nextBand i hi).castSucc, childPrefix i a⟩ : PacketLabel m) =
      PacketLabel.child i (0 : Space i.val) a := by
  refine Sigma.ext (Fin.ext rfl) ?_
  simp [childPrefix, PacketLabel.child]

private theorem backgroundSeries_coef_fn (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (hi : i.val + 1 < m) (l : Fin m) {a : ℝ}
    (ha : a ∈ (C.backgroundAtlas l).tree.children true i 0 ∪
      (C.backgroundAtlas l).tree.children false i 0) (sign : Bool) :
    ((backgroundSeries C D i hi l).coef a).fn sign =
      (C.backgroundAtlas l).raw sign ⟨(nextBand i hi).castSucc, childPrefix i a⟩ := by
  dsimp only [backgroundSeries]
  rw [ite_eq_left ha]
  dsimp only [backgroundCoef]

private theorem symbol_child_use_mem (C : PacketCore Tag F n b) (i : Fin m)
    (hi : i.val + 1 < m) (R : PacketRequest m n k b) {t : TransitionRequest m}
    (ht : t ∈ bandTransitions i R) (node : Fin m) (sign : Bool) (a : ℝ)
    (ha : a ∈ (C.backgroundAtlas node).tree.children true i 0 ∪
      (C.backgroundAtlas node).tree.children false i 0)
    (hle : a ≤ max 0 (t.budget + 1) + 1) :
    ({ sign := sign, label := PacketLabel.child i 0 a, backgroundNode := some node,
       owner := i, region := .fringe } : PacketDomainUse m) ∈
      (symbolDemand C i hi R).domainUses := by
  simp only [symbolDemand]
  refine List.mem_append_right _ ?_
  dsimp only [symbolBackgroundUses]
  refine List.mem_append_right _ ?_
  refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
  refine List.mem_flatMap.mpr ⟨(sign, node), Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
  refine List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ?_, rfl⟩
  rw [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_inter_iff, Set.mem_inter_iff]
  rcases ha with htrue | hfalse
  · exact Or.inl ⟨htrue, Set.mem_Iic.mpr hle⟩
  · exact Or.inr ⟨hfalse, Set.mem_Iic.mpr hle⟩

private theorem backgroundTerm_atoms (C : PacketCore Tag F n b) (l : Fin m)
    (sign : Bool) (j : Fin m) (a : ℝ) (c : PacketAtom C) :
    c ∈ (PacketFormula.mul
        (PacketFormula.exp (PacketFormula.mul (PacketFormula.constant (-(a : ℂ)))
          (PacketFormula.exp (PacketFormula.atom (PacketAtom.logarithm sign j j)))))
        (PacketFormula.atom
          (PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 a)))).atoms ↔
      c = PacketAtom.logarithm sign j j ∨
        c = PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 a) := by
  simp [PacketFormula.atoms]

private theorem mem_backgroundTransition_atoms (C : PacketCore Tag F n b) (l : Fin m)
    (sign : Bool) (j : Fin m) (terms : List ℝ) (c : PacketAtom C) :
    c ∈ (PacketFormula.backgroundTransition l sign j terms).atoms ↔
      c = PacketAtom.background sign j l ∨
        ∃ t ∈ terms, c = PacketAtom.logarithm sign j j ∨
          c = PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 t) := by
  unfold PacketFormula.backgroundTransition PacketFormula.sub PacketFormula.neg
  simp only [PacketFormula.atoms, List.mem_append, List.mem_singleton, List.mem_nil_iff,
    false_or, formula_sum_atoms, List.mem_map]
  constructor
  · rintro (hc | ⟨_f, ⟨t, ht, rfl⟩, hcf⟩)
    · exact Or.inl hc
    · exact Or.inr ⟨t, ht, (backgroundTerm_atoms C l sign j t c).1 hcf⟩
  · rintro (hc | ⟨t, ht, hc⟩)
    · exact Or.inl hc
    · exact Or.inr ⟨_, ⟨t, ht, rfl⟩, (backgroundTerm_atoms C l sign j t c).2 hc⟩

private theorem backgroundTransition_eval_eq (C : PacketCore Tag F n b)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (l : Fin m) (sign : Bool)
    (j : Fin m) (terms : List ℝ) (x : ComplexSpace (n + k)) :
    (PacketFormula.backgroundTransition l sign j terms).eval v x =
      v (PacketAtom.background sign j l) x -
        ((terms.map fun a : ℝ =>
          Complex.exp (-(a : ℂ) * Complex.exp (v (PacketAtom.logarithm sign j j) x)) *
            v (PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 a)) x).sum) := by
  simp only [PacketFormula.backgroundTransition, PacketFormula.sub, PacketFormula.neg,
    PacketFormula.eval, packetFormula_eval_sum, List.map_map, Function.comp_def,
    neg_one_mul, sub_eq_add_neg]

/- Proof sketch. Fix `t` with budget `M`; `t.deeper ∈ W.transitions` (symbol demand). The background
transition at budget `M + 1` gives, at every fringe point, `b_l - ∑_{a∈T'} W^a β^l_a` with jets
of order `N + 1` at most `K_B e^{-(M+1)Y}` (`T'` its truncation terms: children of `sign` below
`max 0 (M+1) + 1`, requested by the symbol demand for both signs). For a cutoff `c₀ ≤ M + 1`,
`b_l - ∑_{a<c₀} W^a β_a` is that remainder plus the terms of `T'` at or above `c₀` (children of
the other sign only are absent: value zero), each at most a constant times
`e^{-(a-η₀)Y} ≤ e^{-(c₀-η₀)Y}` by the child growth below. Coefficient growth: child raws at
band `i+1` grow like `K(Re Z_{i+1} + entering_{i+1})` on `belowSide (i+1) ⊇ fringe i`, at most
`η₀/2 Re Z_i + K` there once the side weight is `2(|K|+1)/(η₀/2)`; representatives from the
requested fringe uses (`E.requested_domains`, `backgroundRaw_lift`). `need R K := 4(|K|+1)/η₀`.
Tools: background transitions `B.background_transition` (Blueprint/PacketData.lean,
`UniformBackgroundTransition`, with `zero_child`), formula evaluations
(`FormulaEvaluation`, `PacketFormula.backgroundTransition`); child growth from
`PacketLabelGrowthAt.background_raw_growth` at band `i + 1` on `belowSide`, with
`fringe_subset_next_belowSide` (PacketCalculus/Pending/PolySourceAlgebra.lean) and
`next_phase_growth_at_margin` (PacketCalculus/Pending/NextPhaseFringeMargin.lean; side weight
`2(|K|+1)/η₀`, the family request refines the symbol demand so its side weight is at least
`R.minimumSideWeight`); weight jets `transitionWeightJet_family_small_loss`; `Re Z ≥ 1` from
`displayedGrowth_point`; the closure sheets `BandApprox*` are NOT inputs here. -/
set_option maxHeartbeats 16000000 in
/-- The current background of node `l` at band `i` is approximated by its band series, with
one derivative more than the request, for every cutoff up to one above a requested band-`i`
budget, once the side weight pays the growth of the background children. The finite order and retained gaps stay fixed on a longer
backward interval, 03-separation.tex:1380–1392 and 04-calculus.tex:46–77,288–313. -/
theorem backgroundSeries_approx_items (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m)
    (hi : i.val + 1 < m) (l : Fin m) :
    ∀ η₀ : ℝ, 0 < η₀ → ∃ need : PacketRequest m n k b → ℝ → ℝ,
      (∀ (R : PacketRequest m n k b) (W K : ℝ), need (R.raiseSideWeight W) K = need R K) ∧
      (∀ (R : PacketRequest m n k b) c (hc : R.backstep ≤ c) K,
        need (R.withBackstep c hc) K = need R K) ∧
      (NeedBeforeCeiling need ∧
      ∀ (R : PacketRequest m n k b) (W : PacketRequest m n k b),
        (symbolDemand C i hi R).Refines W →
        ∀ (ι : Type) (A : ControlledPacketTests F b W ι)
          (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E) (K : ℝ),
          PacketLabelGrowth A E (symbolDemand C i hi R) K → need R K ≤ R.minimumSideWeight →
          ∀ t ∈ bandTransitions i R,
            BandApprox A E (fun a sign z => repValue ((C.backgroundAtlas l).raw sign ⟨i.castSucc, 0⟩)
                ((E a).lift sign i) ((A.test a).input z))
              (backgroundSeries C D i hi l) (wordBound R + 1) η₀ (t.budget + 1)) := by
  classical
  intro η₀ hη₀
  refine ⟨fun _ K => 4 * (|K| + 1) / η₀, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, ?_⟩
  intro R W hRef ι A E B K hGrow hNeed t ht
  rcases hRef with ⟨_, _, hDeriv, hUses, hMin, _, hTrans, _, _, _, _, _, _⟩
  have hη2 : 0 < η₀ / 2 := by positivity
  have hSide : 2 * (|K| + 1) / (η₀ / 2) ≤ W.minimumSideWeight := by
    have hcalc : 2 * (|K| + 1) / (η₀ / 2) = 4 * (|K| + 1) / η₀ := by
      field_simp [hη₀.ne']; ring
    rw [hcalc]
    exact hNeed.trans hMin
  obtain ⟨Hg, hHg, hAt⟩ := hGrow
  obtain ⟨Hm, hHm, hmargin⟩ :=
    next_phase_growth_at_margin B.toUniformPacketBounds |K| (abs_nonneg K) (η₀ / 2) hη2 hSide
  obtain ⟨Bw, _, hWjet⟩ := transitionWeightJet_family_small_loss B (η₀ / 2) hη2
  have hmemW (sign : Bool) : symbolBackgroundTransition t sign ∈ W.transitions :=
    hTrans _ (symbolBackgroundTransition_mem C i hi R ht sign)
  have matched (sign : Bool) : (symbolBackgroundTransition t sign).Matches sign i 0 := by
    have level : t.band = i := of_decide_eq_true (List.mem_filter.mp ht).2
    refine ⟨rfl, ?_⟩
    change (⟨t.band.castSucc, 0⟩ : PacketLabel m) = ⟨i.castSucc, 0⟩
    rw [level]
  let series := backgroundSeries C D i hi l
  let N : ℕ := wordBound R + 1
  let Hcoef : RateThreshold m := ⟨Hg.comparisons ++ Hm.comparisons ++ B.threshold.comparisons⟩
  let Happ : RateThreshold m :=
    ⟨Hcoef.comparisons ++ (transitionWeightLossThreshold A (η₀ / 2)).comparisons⟩
  let Dscale : ℝ := ((m : ℝ) + 1) * Real.exp 1
  have hChildBound :
      ∀ (idx : ι) (sign : Bool) (a : ℝ)
        (ha : a ∈ (C.backgroundAtlas l).tree.children true i 0 ∪
          (C.backgroundAtlas l).tree.children false i 0)
        (hle : a ≤ max 0 (t.budget + 1) + 1)
        (word : List (ComplexDerivativeSlot (n + k))) (hw : word.length ≤ N) (z : ℂ)
        (point : z ∈ bandFringe A E idx sign i)
        (hHgR : Hg.Ready (A.test idx).path z.re)
        (hHmR : Hm.Ready (A.test idx).path z.re)
        (hBR : B.threshold.Ready (A.test idx).path z.re),
        ‖((E idx).backgroundRaw l sign (PacketLabel.child i (0 : Space i.val) a)).jet word z‖ ≤
          Real.exp |K| * Real.exp ((η₀ / 2) *
            (((A.test idx).geometry.determination sign i).scale i z).re) := by
    intro idx sign a ha hle word hw z point hHgR hHmR hBR
    have hz : z ∈ ((A.test idx).geometry.room sign i).fringe := point.1
    let u : PacketDomainUse m := {
      sign := sign, label := PacketLabel.child i (0 : Space i.val) a,
      backgroundNode := some l, owner := i, region := .fringe }
    have hu : u ∈ (symbolDemand C i hi R).domainUses :=
      symbol_child_use_mem C i hi R ht l sign a ha hle
    have hreq : RequestedBackgroundLabel (symbolDemand C i hi R) sign (nextBand i hi)
        (childPrefix i a) l :=
      ⟨u, hu, rfl, rfl, (background_child_label i hi a).symm, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    have hzNext := fringe_subset_next_belowSide (A.test idx).geometry hi hz
    have hraw := hAt.background_raw_growth idx sign (nextBand i hi) (childPrefix i a) l hreq
      word (mem_jetWords.mpr hw) z hzNext.1 ⟨point.2.1, hHgR⟩
      ⟨u, hu, rfl, rfl, (background_child_label i hi a).symm, Or.inr (Or.inl ⟨rfl, rfl⟩), hz⟩
    rw [background_child_label i hi a] at hraw
    let jNext : Fin m := nextBand i hi
    have hscale_pos : 0 < (((A.test idx).geometry.determination sign jNext).scale jNext z).re :=
      (A.test idx).geometry.scale_re_positive le_rfl hzNext.1.1
    have henter_nonneg : 0 ≤ (A.test idx).path.enteringExceptional jNext :=
      (A.test idx).path.enteringExceptional_nonnegative jNext
    have hsum_nonneg : 0 ≤ (((A.test idx).geometry.determination sign jNext).scale jNext z).re +
        (A.test idx).path.enteringExceptional jNext :=
      add_nonneg hscale_pos.le henter_nonneg
    have hK_bound :
        K * (((A.test idx).geometry.determination sign jNext).scale jNext z).re +
          K * (A.test idx).path.enteringExceptional jNext ≤
        |K| * (((A.test idx).geometry.determination sign jNext).scale jNext z).re +
          |K| * (A.test idx).path.enteringExceptional jNext := by
      calc
        K * (((A.test idx).geometry.determination sign jNext).scale jNext z).re +
            K * (A.test idx).path.enteringExceptional jNext =
          K * ((((A.test idx).geometry.determination sign jNext).scale jNext z).re +
            (A.test idx).path.enteringExceptional jNext) := by ring
        _ ≤ |K| * ((((A.test idx).geometry.determination sign jNext).scale jNext z).re +
            (A.test idx).path.enteringExceptional jNext) :=
          mul_le_mul_of_nonneg_right (le_abs_self K) hsum_nonneg
        _ = |K| * (((A.test idx).geometry.determination sign jNext).scale jNext z).re +
            |K| * (A.test idx).path.enteringExceptional jNext := by ring
    have hgrowthAbs := hraw.trans hK_bound
    have hlog := hmargin idx sign i hi z hz hBR hHmR
      (((E idx).backgroundRaw l sign (PacketLabel.child i (0 : Space i.val) a)).jet word z)
      hgrowthAbs
    have hnorm := Hilbert16.Separation.norm_le_exp_of_logPlusNorm_le hlog
    calc
      ‖((E idx).backgroundRaw l sign (PacketLabel.child i (0 : Space i.val) a)).jet word z‖
        ≤ Real.exp ((η₀ / 2) * (((A.test idx).geometry.determination sign i).scale i z).re + |K|) :=
          hnorm
      _ = Real.exp |K| * Real.exp ((η₀ / 2) *
            (((A.test idx).geometry.determination sign i).scale i z).re) := by
          rw [Real.exp_add, mul_comm]
  exact {
    smooth := by
      intro idx sign z point
      have hz : z ∈ ((A.test idx).geometry.room sign i).fringe := point.1
      have hdom : z ∈ (E idx).backgroundRawDomain l sign ⟨i.castSucc, 0⟩ :=
        (E idx).background_zero_prefix l sign i hz.1
      obtain ⟨_, r0, _, hzW, htag, hloc⟩ :=
        ((E idx).backgroundRaw l sign ⟨i.castSucc, 0⟩).locally_represented z hdom
      have hx := (hloc z ⟨hzW, hdom⟩).1
      have hlift := (E idx).backgroundRaw_lift l sign i (0 : Space i.val)
      have hne : Nonempty (RepresentativeAt
          ((C.backgroundAtlas l).raw sign ⟨i.castSucc, 0⟩) ((E idx).lift sign i)
          ((A.test idx).input z)) :=
        ⟨⟨r0, hx, htag.trans hlift⟩⟩
      refine ⟨((C.backgroundAtlas l).raw sign ⟨i.castSucc, 0⟩).domain hne.some.representative,
        ((C.backgroundAtlas l).raw sign ⟨i.castSucc, 0⟩).domain_open _, hne.some.contains, ?_⟩
      simp only [repValue, dif_pos hne]
      exact ((C.backgroundAtlas l).raw sign ⟨i.castSucc, 0⟩).smooth _
    reps := by
      intro c hc hlt idx sign z point
      have hz : z ∈ ((A.test idx).geometry.room sign i).fringe := point.1
      have hle : c ≤ max 0 (t.budget + 1) + 1 := by
        have : c < max 0 (t.budget + 1) + 1 := by
          linarith [hlt, le_max_right 0 (t.budget + 1)]
        exact le_of_lt this
      let u : PacketDomainUse m := {
        sign := sign, label := PacketLabel.child i (0 : Space i.val) c,
        backgroundNode := some l, owner := i, region := .fringe }
      have hu := hUses u (symbol_child_use_mem C i hi R ht l sign c hc hle)
      have hzdom : z ∈ (E idx).backgroundRawDomain l sign
          (PacketLabel.child i (0 : Space i.val) c) := by
        exact point.2.2.2 u hu l rfl (Or.inr (Or.inl ⟨rfl, rfl⟩)) hz
      obtain ⟨_, r0, _, hzW, htag, hloc⟩ :=
        ((E idx).backgroundRaw l sign (PacketLabel.child i (0 : Space i.val) c)).locally_represented
          z hzdom
      have hx := (hloc z ⟨hzW, hzdom⟩).1
      have hlift := (E idx).backgroundRaw_lift l sign (nextBand i hi) (childPrefix i c)
      rw [background_child_label i hi c] at hlift
      have hfun := (backgroundSeries_coef_fn C D i hi l hc sign).trans
        (congrArg ((C.backgroundAtlas l).raw sign) (background_child_label i hi c))
      have hrawRep : RepresentativeAt
          ((C.backgroundAtlas l).raw sign (PacketLabel.child i (0 : Space i.val) c))
          ((E idx).lift sign (nextBand i hi)) ((A.test idx).input z) :=
        ⟨r0, hx, htag.trans hlift⟩
      exact ⟨representative_cast hfun.symm hrawRep⟩
    coef_growth := by
      intro c hc hlt
      refine ⟨Real.exp |K|, Hcoef, ?_, ?_⟩
      · intro e he
        rcases List.mem_append.mp he with he | he
        · rcases List.mem_append.mp he with he | he
          · exact hHg e he
          · exact hHm e he
        · exact B.threshold_expressions e he
      · intro idx sign z point hReady r w hw
        have hz : z ∈ ((A.test idx).geometry.room sign i).fringe := point.1
        have hHgR : Hg.Ready (A.test idx).path z.re := fun e he =>
          hReady e (List.mem_append_left _ (List.mem_append_left _ he))
        have hHmR : Hm.Ready (A.test idx).path z.re := fun e he =>
          hReady e (List.mem_append_left _ (List.mem_append_right _ he))
        have hBR : B.threshold.Ready (A.test idx).path z.re := fun e he =>
          hReady e (List.mem_append_right _ he)
        have hle : c ≤ max 0 (t.budget + 1) + 1 := by
          have : c < max 0 (t.budget + 1) + 1 := by
            linarith [hlt, le_max_right 0 (t.budget + 1)]
          exact le_of_lt this
        have hnorm := hChildBound idx sign c hc hle w hw z point hHgR hHmR hBR
        have hfun := (backgroundSeries_coef_fn C D i hi l hc sign).trans
          (congrArg ((C.backgroundAtlas l).raw sign) (background_child_label i hi c))
        let hrawRep := representative_cast hfun r
        let u : PacketDomainUse m := {
          sign := sign, label := PacketLabel.child i (0 : Space i.val) c,
          backgroundNode := some l, owner := i, region := .fringe }
        have hu := hUses u (symbol_child_use_mem C i hi R ht l sign c hc hle)
        have hzdom : z ∈ (E idx).backgroundRawDomain l sign
            (PacketLabel.child i (0 : Space i.val) c) := by
          exact point.2.2.2 u hu l rfl (Or.inr (Or.inl ⟨rfl, rfl⟩)) hz
        have hlift := (E idx).backgroundRaw_lift l sign (nextBand i hi) (childPrefix i c)
        rw [background_child_label i hi c] at hlift
        let hrE : RepresentativeAt
            ((C.backgroundAtlas l).raw sign (PacketLabel.child i (0 : Space i.val) c))
            ((E idx).backgroundRaw l sign (PacketLabel.child i (0 : Space i.val) c)).lift
            ((A.test idx).input z) :=
          ⟨hrawRep.representative, hrawRep.contains, hrawRep.same_lift.trans hlift.symm⟩
        have hjet := evaluation_jet_at_representative
          ((E idx).backgroundRaw l sign (PacketLabel.child i (0 : Space i.val) c)) hzdom hrE w
        rw [representative_cast_jet hfun r w, ← hjet]
        have hY : 0 < (((A.test idx).geometry.determination sign i).scale i z).re :=
          (A.test idx).geometry.scale_re_positive le_rfl hz.1
        refine hnorm.trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
        exact Real.exp_le_exp.mpr (by nlinarith [hη₀.le, hY.le])
    approx := by
      intro c hcmax
      let factorBound : ℝ → ℝ := fun a =>
        ((jetWords (n + k) N).toList.map fun w =>
          transitionWeightJetFactor F i w a Bw Dscale).foldr max 0
      let termConst : ℝ → ℝ := fun a => (2 : ℝ) ^ N * factorBound a * Real.exp |K|
      let UbS := fun sgn =>
        B.background_transition l sgn i (symbolBackgroundTransition t sgn) (hmemW sgn) (matched sgn)
      let extraConst : Bool → ℝ := fun sgn =>
        ∑ a ∈ (UbS sgn).truncation.terms.filter (fun a => c ≤ a), termConst a
      let Kapprox : ℝ := B.constant + extraConst true + extraConst false
      have hterm_nonneg (a : ℝ) : 0 ≤ termConst a := by
        refine mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) ?_) (Real.exp_nonneg _)
        exact foldr_max_zero_nonneg _
      have hextra_nonneg (sgn : Bool) : 0 ≤ extraConst sgn :=
        Finset.sum_nonneg fun a _ => hterm_nonneg a
      refine ⟨Kapprox, Happ, ?_, ?_⟩
      · intro e he
        rcases List.mem_append.mp he with he | he
        · rcases List.mem_append.mp he with he | he
          · rcases List.mem_append.mp he with he | he
            · exact hHg e he
            · exact hHm e he
          · exact B.threshold_expressions e he
        · exact transitionWeightLossThreshold_expressions A (η₀ / 2) e he
      · intro idx sign z point hReady ρ r
        have hz : z ∈ ((A.test idx).geometry.room sign i).fringe := point.1
        have hHgR : Hg.Ready (A.test idx).path z.re := fun e he =>
          hReady e (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _ he)))
        have hHmR : Hm.Ready (A.test idx).path z.re := fun e he =>
          hReady e (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_right _ he)))
        have hBR : B.threshold.Ready (A.test idx).path z.re := fun e he =>
          hReady e (List.mem_append_left _ (List.mem_append_right _ he))
        have hLossR : (transitionWeightLossThreshold A (η₀ / 2)).Ready (A.test idx).path z.re :=
          fun e he => hReady e (List.mem_append_right _ he)
        set Y : ℝ := (((A.test idx).geometry.determination sign i).scale i z).re with hYdef
        have hY : 0 < Y := (A.test idx).geometry.scale_re_positive le_rfl hz.1
        let x : ComplexSpace (n + k) := (A.test idx).input z
        let Ub := UbS sign
        let T := Ub.truncation.terms
        let S := series.terms c
        obtain ⟨room, hxRoom, hroomLift, _, _⟩ := exists_band_room (E idx) sign i hz.1
        obtain ⟨W0, v, hW0, hx0, hatoms, _, hjetΦ⟩ := (Ub.evaluation idx).local_formula z ⟨hz, point.2.1, hBR⟩
        have hBgAtom : PacketAtom.background sign i l ∈
            (PacketFormula.backgroundTransition l sign i T.toList).atoms :=
          (mem_backgroundTransition_atoms C l sign i T.toList _).2 (Or.inl rfl)
        obtain ⟨rB, hBtag, hBdom, hBeq⟩ := hatoms _ hBgAtom
        let childAtom : ℝ → PacketAtom C := fun a =>
          PacketAtom.backgroundRaw l sign (PacketLabel.child i (0 : Space i.val) a)
        let logAtom : PacketAtom C := PacketAtom.logarithm sign i i
        have hLogMem (a : ℝ) (ha : a ∈ T) : logAtom ∈
            (PacketFormula.backgroundTransition l sign i T.toList).atoms :=
          (mem_backgroundTransition_atoms C l sign i T.toList logAtom).2
            (Or.inr ⟨a, Finset.mem_toList.mpr ha, Or.inl rfl⟩)
        have hChildMem (a : ℝ) (ha : a ∈ T) : childAtom a ∈
            (PacketFormula.backgroundTransition l sign i T.toList).atoms :=
          (mem_backgroundTransition_atoms C l sign i T.toList (childAtom a)).2
            (Or.inr ⟨a, Finset.mem_toList.mpr ha, Or.inr rfl⟩)
        let logExists (a : ℝ) (ha : a ∈ T) := hatoms logAtom (hLogMem a ha)
        let childExists (a : ℝ) (ha : a ∈ T) := hatoms (childAtom a) (hChildMem a ha)
        let rL (a : ℝ) (ha : a ∈ T) := (logExists a ha).choose
        let rC (a : ℝ) (ha : a ∈ T) := (childExists a ha).choose
        have hLdom (a : ℝ) (ha : a ∈ T) : W0 ⊆ (C.logarithm sign i i).domain (rL a ha) :=
          (logExists a ha).choose_spec.2.1
        have hCdom (a : ℝ) (ha : a ∈ T) :
            W0 ⊆ ((C.backgroundAtlas l).raw sign (PacketLabel.child i (0 : Space i.val) a)).domain
              (rC a ha) :=
          (childExists a ha).choose_spec.2.1
        have hLeq (a : ℝ) (ha : a ∈ T) :
            Set.EqOn (v logAtom) ((C.logarithm sign i i).value (rL a ha)) W0 :=
          (logExists a ha).choose_spec.2.2
        have hCeq (a : ℝ) (ha : a ∈ T) : Set.EqOn (v (childAtom a))
            (((C.backgroundAtlas l).raw sign (PacketLabel.child i (0 : Space i.val) a)).value
              (rC a ha)) W0 :=
          (childExists a ha).choose_spec.2.2
        let parentB : ComplexSpace (n + k) → ℂ := (C.background sign i l).value rB
        let formulaProd : ℝ → ComplexSpace (n + k) → ℂ := fun a =>
          if ha : a ∈ T then
            fun y => Complex.exp (-(a : ℂ) * Complex.exp
                ((C.logarithm sign i i).value (rL a ha) y)) *
              ((C.backgroundAtlas l).raw sign (PacketLabel.child i (0 : Space i.val) a)).value
                (rC a ha) y
          else fun _ => 0
        let formulaDiff : ComplexSpace (n + k) → ℂ := fun y => parentB y - ∑ a ∈ T, formulaProd a y
        have hformulaSmooth : ContDiffOn ℝ (⊤ : ℕ∞) formulaDiff W0 := by
          refine ContDiffOn.sub ?_ ?_
          · exact ((C.background sign i l).smooth rB).mono hBdom
          · refine ContDiffOn.sum fun a ha => ?_
            have hprod : formulaProd a = fun y =>
                Complex.exp (-(a : ℂ) * Complex.exp
                    ((C.logarithm sign i i).value (rL a ha) y)) *
                  ((C.backgroundAtlas l).raw sign
                    (PacketLabel.child i (0 : Space i.val) a)).value (rC a ha) y := by
              funext y; simp only [formulaProd, dif_pos ha]
            rw [hprod]
            refine ContDiffOn.mul ?_ ?_
            · refine ContDiffOn.mono ?_ (hLdom a ha)
              exact ((((contDiffOn_const (c := (-(a : ℂ)))
                (s := (C.logarithm sign i i).domain (rL a ha))).mul
                (((C.logarithm sign i i).smooth (rL a ha)).cexp))).cexp)
            · exact (((C.backgroundAtlas l).raw sign
                (PacketLabel.child i (0 : Space i.val) a)).smooth (rC a ha)).mono (hCdom a ha)
        have heval (y) (hy : y ∈ W0) :
            (PacketFormula.backgroundTransition l sign i T.toList).eval v y = formulaDiff y := by
          rw [backgroundTransition_eval_eq, Finset.sum_map_toList]
          congr 1
          · simpa [parentB, PacketAtom.function] using hBeq hy
          · refine Finset.sum_congr rfl fun a ha => ?_
            simp only [formulaProd, dif_pos ha]
            rw [hLeq a ha hy, hCeq a ha hy]
        have hUbJet (u : List (ComplexDerivativeSlot (n + k))) :
            (Ub.evaluation idx).jet u z = complexIndependentJet u formulaDiff x := by
          have hagree := Hilbert16.PacketCalculus.complexIndependentJet_eventuallyEq u formulaDiff
            ((PacketFormula.backgroundTransition l sign i T.toList).eval v) W0 hW0
            (smooth_jets_differentiable formulaDiff W0 hW0 hformulaSmooth)
            (fun y hy => (heval y hy).symm) x hx0
          exact (hjetΦ u).trans hagree.symm
        have hformExpand (u : List (ComplexDerivativeSlot (n + k))) :
            complexIndependentJet u formulaDiff x =
              complexIndependentJet u parentB x -
                ∑ a ∈ T, complexIndependentJet u (formulaProd a) x := by
          have hP := smooth_jets_differentiable parentB W0 hW0
            (((C.background sign i l).smooth rB).mono hBdom)
          have hF : ∀ a ∈ T, ∀ u y, y ∈ W0 →
              DifferentiableAt ℝ (complexIndependentJet u (formulaProd a)) y := by
            intro a ha u y hy
            have hprod : formulaProd a = fun y =>
                Complex.exp (-(a : ℂ) * Complex.exp
                    ((C.logarithm sign i i).value (rL a ha) y)) *
                  ((C.backgroundAtlas l).raw sign
                    (PacketLabel.child i (0 : Space i.val) a)).value (rC a ha) y := by
              funext y; simp only [formulaProd, dif_pos ha]
            rw [hprod]
            have hDopen : IsOpen ((C.logarithm sign i i).domain (rL a ha) ∩
                ((C.backgroundAtlas l).raw sign
                  (PacketLabel.child i (0 : Space i.val) a)).domain (rC a ha)) :=
              ((C.logarithm sign i i).domain_open _).inter
                (((C.backgroundAtlas l).raw sign _).domain_open _)
            have hyD : y ∈ (C.logarithm sign i i).domain (rL a ha) ∩
                ((C.backgroundAtlas l).raw sign
                  (PacketLabel.child i (0 : Space i.val) a)).domain (rC a ha) :=
              ⟨hLdom a ha hy, hCdom a ha hy⟩
            have hweight : ContDiffOn ℝ (⊤ : ℕ∞)
                (fun y => Complex.exp (-(a : ℂ) * Complex.exp
                  ((C.logarithm sign i i).value (rL a ha) y)))
                ((C.logarithm sign i i).domain (rL a ha)) :=
              ((((contDiffOn_const (c := (-(a : ℂ)))
                (s := (C.logarithm sign i i).domain (rL a ha))).mul
                (((C.logarithm sign i i).smooth (rL a ha)).cexp))).cexp)
            have hchild : ContDiffOn ℝ (⊤ : ℕ∞)
                (fun y => ((C.backgroundAtlas l).raw sign
                  (PacketLabel.child i (0 : Space i.val) a)).value (rC a ha) y)
                (((C.backgroundAtlas l).raw sign
                  (PacketLabel.child i (0 : Space i.val) a)).domain (rC a ha)) :=
              ((C.backgroundAtlas l).raw sign _).smooth _
            exact (smooth_jets_differentiable _ _ hDopen
              ((hweight.mono fun _ ht => ht.1).mul (hchild.mono fun _ ht => ht.2)) u y hyD)
          exact remainder_jet_expand parentB T formulaProd u W0 hW0 hP hF x hx0
        let raw0 := (C.backgroundAtlas l).raw sign ⟨i.castSucc, 0⟩
        let childRaw : ℝ → LiftedFunction Tag (n + k) := fun a =>
          (C.backgroundAtlas l).raw sign (PacketLabel.child i (0 : Space i.val) a)
        have hdom0 : z ∈ (E idx).backgroundRawDomain l sign ⟨i.castSucc, 0⟩ :=
          (E idx).background_zero_prefix l sign i hz.1
        obtain ⟨_, rParent, _, hzPar, htagParent, hlocParent⟩ :=
          ((E idx).backgroundRaw l sign ⟨i.castSucc, 0⟩).locally_represented z hdom0
        have hlift0 := (E idx).backgroundRaw_lift l sign i (0 : Space i.val)
        have hne : Nonempty (RepresentativeAt raw0 ((E idx).lift sign i)
            ((A.test idx).input z)) :=
          ⟨⟨rParent, (hlocParent z ⟨hzPar, hdom0⟩).1, htagParent.trans hlift0⟩⟩
        let userTerm : ℝ → ComplexSpace (n + k) → ℂ := fun a y =>
          if ha : a ∈ S then
            bandWeight ρ a y *
              ((series.coef a).fn sign).value (r a ha).representative y
          else 0
        let U : Set (ComplexSpace (n + k)) :=
          raw0.domain hne.some.representative ∩
            (C.logarithm sign i i).domain ρ.representative ∩
            ⋂ c' ∈ S.attach,
              ((series.coef c'.1).fn sign).domain (r c'.1 c'.2).representative
        have hUopen : IsOpen U :=
          (IsOpen.inter (raw0.domain_open _) ((C.logarithm sign i i).domain_open _)) |>.inter
            (isOpen_biInter_finset fun c' _ =>
              ((series.coef c'.1).fn sign).domain_open _)
        have hxU : x ∈ U := by
          refine ⟨⟨hne.some.contains, ρ.contains⟩, ?_⟩
          rw [mem_iInter₂]
          intro c' hc'
          exact (r c'.1 c'.2).contains
        have hPdiff : ∀ u y, y ∈ U →
            DifferentiableAt ℝ (complexIndependentJet u (raw0.value hne.some.representative)) y :=
          smooth_jets_differentiable _ U hUopen
            ((raw0.smooth _).mono fun _ hy => hy.1.1)
        have hFdiff : ∀ a ∈ S, ∀ u y, y ∈ U →
            DifferentiableAt ℝ (complexIndependentJet u (userTerm a)) y := by
          intro a ha u y hy
          have hrewrite : userTerm a = fun y =>
              Complex.exp (-(a : ℂ) * Complex.exp
                ((C.logarithm sign i i).value ρ.representative y)) *
                ((series.coef a).fn sign).value (r a ha).representative y := by
            funext y
            change (if ha : a ∈ S then
                bandWeight ρ a y *
                  ((series.coef a).fn sign).value (r a ha).representative y
              else 0) = _
            rw [dite_eq_left ha, bandWeight]
          rw [hrewrite]
          let D := (C.logarithm sign i i).domain ρ.representative ∩
            ((series.coef a).fn sign).domain (r a ha).representative
          have hDopen : IsOpen D :=
            ((C.logarithm sign i i).domain_open _).inter
              (((series.coef a).fn sign).domain_open _)
          have hyD : y ∈ D := by
            refine ⟨hy.1.2, ?_⟩
            have hyU := hy.2
            rw [mem_iInter₂] at hyU
            exact hyU ⟨a, ha⟩ (Finset.mem_attach _ _)
          have hweight : ContDiffOn ℝ (⊤ : ℕ∞)
              (fun y => Complex.exp (-(a : ℂ) * Complex.exp
                ((C.logarithm sign i i).value ρ.representative y)))
              ((C.logarithm sign i i).domain ρ.representative) :=
            ((((contDiffOn_const (c := (-(a : ℂ)))
              (s := (C.logarithm sign i i).domain ρ.representative)).mul
              (((C.logarithm sign i i).smooth ρ.representative).cexp))).cexp)
          have hchild : ContDiffOn ℝ (⊤ : ℕ∞)
              (((series.coef a).fn sign).value (r a ha).representative)
              (((series.coef a).fn sign).domain (r a ha).representative) :=
            ((series.coef a).fn sign).smooth _
          exact smooth_jets_differentiable _ D hDopen
            ((hweight.mono fun _ ht => ht.1).mul (hchild.mono fun _ ht => ht.2)) u y hyD
        have hset : S.filter (fun a => a ∈ (C.backgroundAtlas l).tree.children sign i 0) =
            T.filter (fun a => a < c) := by
          ext a
          simp only [S, T, Finset.mem_filter, TailSeries.mem_terms]
          constructor
          · rintro ⟨⟨hsup, hlt⟩, hchild⟩
            have hcut : a < Ub.truncation.cutoff :=
              lt_trans (lt_of_lt_of_le hlt hcmax) Ub.truncation.deeper
            exact ⟨(Ub.truncation.exact_terms a).2 ⟨hchild, hcut⟩, hlt⟩
          · rintro ⟨hTm, hlt⟩
            have hchild : a ∈ (C.backgroundAtlas l).tree.children sign i 0 :=
              ((Ub.truncation.exact_terms a).1 hTm).1
            have hsup : a ∈ series.support := by
              cases sign with
              | true => exact Or.inl hchild
              | false => exact Or.inr hchild
            exact ⟨⟨hsup, hlt⟩, hchild⟩
        have hsumFun (y : ComplexSpace (n + k)) :
            (∑ c' ∈ S.attach, bandWeight ρ c'.1 y *
              ((series.coef c'.1).fn sign).value (r c'.1 c'.2).representative y) =
              ∑ a ∈ S, userTerm a y := by
          refine Eq.trans ?_ (Finset.sum_attach S (fun a => userTerm a y))
          refine Finset.sum_congr rfl fun c' _ => ?_
          simp only [userTerm, dif_pos c'.2]
        intro w hw
        have hrepFun : repValue raw0 ((E idx).lift sign i) ((A.test idx).input z) =
            raw0.value hne.some.representative := by
          rw [repValue, dite_eq_left hne]
        have hFuneq :
            (fun y => raw0.value hne.some.representative y -
              ∑ c' ∈ ((backgroundSeries C D i hi l).terms c).attach,
                bandWeight ρ c'.1 y *
                  (((backgroundSeries C D i hi l).coef c'.1).fn sign).value
                    (r c'.1 c'.2).representative y) =
            (fun y => raw0.value hne.some.representative y - ∑ a ∈ S, userTerm a y) := by
          funext y
          have hsum := hsumFun y
          dsimp only [series, S] at hsum
          exact congrArg (fun t => raw0.value hne.some.representative y - t) hsum
        rw [hrepFun, hFuneq]
        have hbelow : z ∈ ((A.test idx).geometry.room sign i).belowSide :=
          BandRoom.fringe_subset_belowSide _ hz
        have hWordW : w ∈ W.derivatives := hDeriv (mem_jetWords.mpr hw)
        have hExpand := remainder_jet_expand (raw0.value hne.some.representative) S userTerm w
          U hUopen hPdiff hFdiff x hxU
        have hparentJets : complexIndependentJet w (raw0.value hne.some.representative) x =
            complexIndependentJet w parentB x := by
          have hrepEq := representative_jet_eq raw0 hne.some
            ⟨rParent, (hlocParent z ⟨hzPar, hdom0⟩).1, htagParent.trans hlift0⟩ w
          have hrawEval := evaluation_jet_at_representative
            ((E idx).backgroundRaw l sign ⟨i.castSucc, 0⟩) hdom0
            ⟨rParent, (hlocParent z ⟨hzPar, hdom0⟩).1, htagParent⟩ w
          have hzero := (E idx).background_zero_value l sign i w z hz.1
          have hbgEval := evaluation_jet_at_representative
            ((E idx).background sign i l) hz.1 ⟨rB, hBdom hx0, hBtag⟩ w
          exact hrepEq.trans (hrawEval.symm.trans (hzero.trans hbgEval))
        have hAbsent (a : ℝ) (haS : a ∈ S)
            (haNot : a ∉ (C.backgroundAtlas l).tree.children sign i 0) :
            complexIndependentJet w (userTerm a) x = 0 := by
          have hmem := (TailSeries.mem_terms series c a).mp haS
          have hfun := (backgroundSeries_coef_fn C D i hi l hmem.1 sign).trans
            (congrArg ((C.backgroundAtlas l).raw sign) (background_child_label i hi a))
          have hzeroFun : userTerm a =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
            filter_upwards [(((series.coef a).fn sign).domain_open
              (r a haS).representative).mem_nhds (r a haS).contains] with y hy
            simp only [userTerm, dif_pos haS]
            have hyRaw := (representative_cast_domain hfun (r a haS) y).mp hy
            rw [representative_cast_value hfun (r a haS) y,
              (C.backgroundAtlas l).absent_raw sign i (0 : Space i.val) a haNot
                (representative_cast hfun (r a haS)).representative y hyRaw,
              mul_zero]
          exact (Hilbert16.Blueprint.complexIndependentJet_eventuallyEq hzeroFun w).self_of_nhds.trans
            (complexIndependentJet_zero w x)
        have hAgree (a : ℝ) (haS : a ∈ S)
            (hchild : a ∈ (C.backgroundAtlas l).tree.children sign i 0) :
            complexIndependentJet w (userTerm a) x =
              complexIndependentJet w (formulaProd a) x := by
          have hmem := (TailSeries.mem_terms series c a).mp haS
          have hcut : a < Ub.truncation.cutoff :=
            lt_trans (lt_of_lt_of_le hmem.2 hcmax) Ub.truncation.deeper
          have haT : a ∈ T := (Ub.truncation.exact_terms a).2 ⟨hchild, hcut⟩
          have haUnion : a ∈ (C.backgroundAtlas l).tree.children true i 0 ∪
              (C.backgroundAtlas l).tree.children false i 0 := by
            cases sign with
            | true => exact Or.inl hchild
            | false => exact Or.inr hchild
          have hfun := (backgroundSeries_coef_fn C D i hi l haUnion sign).trans
            (congrArg ((C.backgroundAtlas l).raw sign) (background_child_label i hi a))
          have hLtag : (C.logarithm sign i i).tag (rL a haT) = (E idx).lift sign i :=
            (logExists a haT).choose_spec.1.trans ((E idx).logarithm_lift sign i i)
          have hliftC := (E idx).backgroundRaw_lift l sign (nextBand i hi) (childPrefix i a)
          rw [background_child_label i hi a] at hliftC
          have hCtag : (childRaw a).tag (rC a haT) = (E idx).lift sign (nextBand i hi) :=
            (childExists a haT).choose_spec.1.trans hliftC
          have heq : userTerm a =ᶠ[𝓝 x] formulaProd a := by
            filter_upwards [
              ((C.logarithm sign i i).domain_open ρ.representative).mem_nhds ρ.contains,
              ((C.logarithm sign i i).domain_open (rL a haT)).mem_nhds (hLdom a haT hx0),
              (((series.coef a).fn sign).domain_open (r a haS).representative).mem_nhds
                (r a haS).contains,
              ((childRaw a).domain_open (rC a haT)).mem_nhds (hCdom a haT hx0)
            ] with y hyρ hyL hyUser hyC
            simp only [userTerm, formulaProd, dif_pos haS, dif_pos haT, bandWeight]
            rw [representative_cast_value hfun (r a haS) y]
            have hlog := (C.logarithm sign i i).overlap ρ.representative (rL a haT)
              (ρ.same_lift.trans hLtag.symm) ⟨hyρ, hyL⟩
            have htagCast :=
              (representative_cast_tag hfun (r a haS)).trans
                ((r a haS).same_lift.trans hCtag.symm)
            have hyCast := (representative_cast_domain hfun (r a haS) y).mp hyUser
            have hch := (childRaw a).overlap
              (representative_cast hfun (r a haS)).representative (rC a haT)
              htagCast ⟨hyCast, hyC⟩
            rw [hlog, hch]
          exact (Hilbert16.Blueprint.complexIndependentJet_eventuallyEq heq w).self_of_nhds
        have hsumUser : ∑ a ∈ S, complexIndependentJet w (userTerm a) x =
            ∑ a ∈ T.filter (fun a => a < c), complexIndependentJet w (formulaProd a) x := by
          have hsplit := Finset.sum_filter_add_sum_filter_not S
            (fun a => a ∈ (C.backgroundAtlas l).tree.children sign i 0)
            (fun a => complexIndependentJet w (userTerm a) x)
          have hzero : ∑ a ∈ S.filter (fun a =>
              a ∉ (C.backgroundAtlas l).tree.children sign i 0),
              complexIndependentJet w (userTerm a) x = 0 := by
            refine Finset.sum_eq_zero fun a ha => ?_
            exact hAbsent a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
          have hyes : ∑ a ∈ S.filter (fun a =>
              a ∈ (C.backgroundAtlas l).tree.children sign i 0),
              complexIndependentJet w (userTerm a) x =
              ∑ a ∈ T.filter (fun a => a < c),
                complexIndependentJet w (formulaProd a) x := by
            refine Finset.sum_congr hset fun a ha => ?_
            rw [← hset] at ha
            exact hAgree a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
          rw [← hsplit, hyes, hzero, add_zero]
        have hOne (a : ℝ) (haT : a ∈ T) (hac : c ≤ a) :
            ‖complexIndependentJet w (formulaProd a) x‖ ≤
              termConst a * Real.exp (-(c - η₀) * Y) := by
          have haChild : a ∈ (C.backgroundAtlas l).tree.children sign i 0 :=
            ((Ub.truncation.exact_terms a).1 haT).1
          have haUnion : a ∈ (C.backgroundAtlas l).tree.children true i 0 ∪
              (C.backgroundAtlas l).tree.children false i 0 := by
            cases sign with
            | true => exact Or.inl haChild
            | false => exact Or.inr haChild
          have hleA : a ≤ max 0 (t.budget + 1) + 1 := by
            have hltM : a < max 0 (symbolBackgroundTransition t sign).budget + 1 :=
              Ub.truncation_terms a haT
            have hm : (symbolBackgroundTransition t sign).budget = t.budget + 1 := rfl
            rw [hm] at hltM
            exact le_of_lt hltM
          let uUse : PacketDomainUse m := {
            sign := sign, label := PacketLabel.child i (0 : Space i.val) a,
            backgroundNode := some l, owner := i, region := .fringe }
          have huUse := hUses uUse (symbol_child_use_mem C i hi R ht l sign a haUnion hleA)
          have hzdom : z ∈ (E idx).backgroundRawDomain l sign
              (PacketLabel.child i (0 : Space i.val) a) := by
            exact point.2.2.2 uUse huUse l rfl (Or.inr (Or.inl ⟨rfl, rfl⟩)) hz
          let weight : ComplexSpace (n + k) → ℂ := fun y =>
            Complex.exp (-(a : ℂ) * Complex.exp
              ((C.logarithm sign i i).value (rL a haT) y))
          let child : ComplexSpace (n + k) → ℂ := fun y => (childRaw a).value (rC a haT) y
          have hprod : formulaProd a = fun y => weight y * child y := by
            funext y
            simp only [formulaProd, dif_pos haT]
            rfl
          rw [hprod]
          have hDopen : IsOpen ((C.logarithm sign i i).domain (rL a haT) ∩
              (childRaw a).domain (rC a haT)) :=
            ((C.logarithm sign i i).domain_open _).inter ((childRaw a).domain_open _)
          have hxD : x ∈ (C.logarithm sign i i).domain (rL a haT) ∩
              (childRaw a).domain (rC a haT) :=
            ⟨hLdom a haT hx0, hCdom a haT hx0⟩
          have hweightS : ContDiffOn ℝ (⊤ : ℕ∞) weight
              ((C.logarithm sign i i).domain (rL a haT)) := by
            dsimp only [weight]
            exact ((((contDiffOn_const (c := (-(a : ℂ)))
              (s := (C.logarithm sign i i).domain (rL a haT))).mul
              (((C.logarithm sign i i).smooth (rL a haT)).cexp))).cexp)
          have hchildS : ContDiffOn ℝ (⊤ : ℕ∞) child ((childRaw a).domain (rC a haT)) := by
            dsimp only [child]
            exact (childRaw a).smooth _
          have hwD := smooth_jets_differentiable weight _ hDopen
            (hweightS.mono fun _ ht => ht.1)
          have hcD := smooth_jets_differentiable child _ hDopen
            (hchildS.mono fun _ ht => ht.2)
          have hLeib := complexIndependentJet_mul_all_norm w weight child _ hDopen hwD hcD x hxD
          have hqpBound : ∀ qp ∈ wordSplits w,
              ‖complexIndependentJet qp.1 weight x‖ * ‖complexIndependentJet qp.2 child x‖ ≤
                factorBound a * Real.exp |K| * Real.exp (-(c - η₀) * Y) := by
            intro qp hqp
            have hsub := wordSplits_sublist w qp hqp
            have hlen1 : qp.1.length ≤ N := hsub.1.length_le.trans hw
            have hlen2 : qp.2.length ≤ N := hsub.2.length_le.trans hw
            have hmem1 : qp.1 ∈ W.derivatives := hDeriv (mem_jetWords.mpr hlen1)
            have hjetW : complexIndependentJet qp.1 weight x =
                transitionWeightJet (E idx) sign i a qp.1 z := by
              have hEq : weight =ᶠ[𝓝 x]
                  fun y => Complex.exp (-(a : ℂ) * room.scaleValue i y) := by
                filter_upwards [
                  ((C.logarithm sign i i).domain_open (room.logarithm i)).mem_nhds
                    (((room.mem_domain x).mp hxRoom).1 i),
                  ((C.logarithm sign i i).domain_open (rL a haT)).mem_nhds (hLdom a haT hx0)
                ] with y hyR hyL
                have htag : (C.logarithm sign i i).tag (rL a haT) =
                    (C.logarithm sign i i).tag (room.logarithm i) :=
                  ((logExists a haT).choose_spec.1.trans
                    ((E idx).logarithm_lift sign i i)).trans
                    (hroomLift.symm.trans (room.logarithm_lift i).symm)
                have hlog := (C.logarithm sign i i).overlap (rL a haT) (room.logarithm i)
                  htag ⟨hyL, hyR⟩
                simp only [weight, CurrentRoom.scaleValue, hlog]
              exact (Hilbert16.Blueprint.complexIndependentJet_eventuallyEq hEq qp.1).self_of_nhds.trans
                (transitionWeightJet_eq_complexIndependentJet (E idx) sign i a qp.1
                  hz.1 room hxRoom hroomLift)
            have hwt := hWjet idx sign i a qp.1 hmem1 z hbelow hBR hLossR
            rw [← hjetW] at hwt
            have hjetC := evaluation_jet_at_representative
              ((E idx).backgroundRaw l sign (PacketLabel.child i (0 : Space i.val) a)) hzdom
              ⟨rC a haT, hCdom a haT hx0, (childExists a haT).choose_spec.1⟩ qp.2
            have hchildN := hChildBound idx sign a haUnion hleA qp.2 hlen2 z point hHgR hHmR hBR
            rw [hjetC] at hchildN
            let fac : ℝ := transitionWeightJetFactor F i qp.1 a Bw Dscale
            have hfac : fac ≤ factorBound a :=
              le_foldr_max_zero _
                fac
                (List.mem_map.mpr ⟨qp.1, Finset.mem_toList.mpr (mem_jetWords.mpr hlen1), rfl⟩)
            calc
              ‖complexIndependentJet qp.1 weight x‖ * ‖complexIndependentJet qp.2 child x‖
                ≤ (fac * Real.exp (-(a - η₀ / 2) * Y)) *
                    ‖complexIndependentJet qp.2 child x‖ :=
                  mul_le_mul_of_nonneg_right hwt (norm_nonneg _)
              _ ≤ (fac * Real.exp (-(a - η₀ / 2) * Y)) *
                    (Real.exp |K| * Real.exp ((η₀ / 2) * Y)) :=
                  mul_le_mul_of_nonneg_left hchildN
                    (mul_nonneg (transitionWeightJetFactor_nonneg _ _ _ _ _ _)
                      (Real.exp_nonneg _))
              _ = fac * Real.exp |K| * Real.exp (-(a - η₀) * Y) := by
                  calc
                    (fac * Real.exp (-(a - η₀ / 2) * Y)) *
                        (Real.exp |K| * Real.exp ((η₀ / 2) * Y))
                      = fac * Real.exp |K| *
                          (Real.exp (-(a - η₀ / 2) * Y) * Real.exp ((η₀ / 2) * Y)) := by ring
                    _ = fac * Real.exp |K| *
                          Real.exp ((-(a - η₀ / 2) + η₀ / 2) * Y) := by
                        rw [← Real.exp_add]
                        congr 1
                        ring_nf
                    _ = fac * Real.exp |K| * Real.exp (-(a - η₀) * Y) := by
                        congr 1
                        congr 1
                        ring_nf
              _ ≤ factorBound a * Real.exp |K| * Real.exp (-(a - η₀) * Y) := by
                  apply mul_le_mul_of_nonneg_right
                  · exact mul_le_mul_of_nonneg_right hfac (Real.exp_nonneg _)
                  · exact Real.exp_nonneg _
              _ ≤ factorBound a * Real.exp |K| * Real.exp (-(c - η₀) * Y) := by
                  apply mul_le_mul_of_nonneg_left
                  · exact Real.exp_le_exp.mpr (by nlinarith [hac, hY.le])
                  · exact mul_nonneg (foldr_max_zero_nonneg _) (Real.exp_nonneg _)
          have hterms : ∀ b ∈ (wordSplits w).map fun qp =>
              ‖complexIndependentJet qp.1 weight x‖ * ‖complexIndependentJet qp.2 child x‖,
              b ≤ factorBound a * Real.exp |K| * Real.exp (-(c - η₀) * Y) := by
            intro b hb
            obtain ⟨qp, hqp, rfl⟩ := List.mem_map.mp hb
            exact hqpBound qp hqp
          have hlen : ((wordSplits w).length : ℝ) ≤ (2 : ℝ) ^ N := by
            calc
              ((wordSplits w).length : ℝ) = ((2 ^ w.length : ℕ) : ℝ) := by
                rw [wordSplits_card]
              _ = (2 : ℝ) ^ w.length := by norm_cast
              _ ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hw
          have hconst :
              (2 : ℝ) ^ N * (factorBound a * Real.exp |K| * Real.exp (-(c - η₀) * Y)) =
                termConst a * Real.exp (-(c - η₀) * Y) := by
            dsimp only [termConst]
            ring
          refine hLeib.trans ?_
          refine (list_sum_le_length_mul _ _ hterms).trans ?_
          rw [List.length_map]
          refine le_trans ?_ (le_of_eq hconst)
          exact mul_le_mul_of_nonneg_right hlen
            (mul_nonneg (mul_nonneg (foldr_max_zero_nonneg _) (Real.exp_nonneg _))
              (Real.exp_nonneg _))
        have hUbBound : ‖(Ub.evaluation idx).jet w z‖ ≤
            B.constant * Real.exp (-(c - η₀) * Y) := by
          have hEst := Ub.estimate idx w hWordW z ⟨hz, point.2.1, hBR⟩
          refine hEst.trans (mul_le_mul_of_nonneg_left ?_ B.constant_positive.le)
          refine Real.exp_le_exp.mpr ?_
          have hM : (symbolBackgroundTransition t sign).budget = t.budget + 1 := rfl
          rw [hM]
          nlinarith [hcmax, hη₀.le, hY.le]
        have hExtra : ‖∑ a ∈ T.filter (fun a => c ≤ a),
            complexIndependentJet w (formulaProd a) x‖ ≤
            extraConst sign * Real.exp (-(c - η₀) * Y) := by
          refine (norm_sum_le _ _).trans ?_
          refine le_trans (Finset.sum_le_sum fun a ha =>
            hOne a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2) ?_
          dsimp only [extraConst, Ub, T]
          rw [← Finset.sum_mul]
        have hJet : complexIndependentJet w
            (fun y => raw0.value hne.some.representative y - ∑ a ∈ S, userTerm a y) x =
            (Ub.evaluation idx).jet w z +
              ∑ a ∈ T.filter (fun a => c ≤ a),
                complexIndependentJet w (formulaProd a) x := by
          rw [hExpand, hparentJets, hsumUser]
          have hUbEq : (Ub.evaluation idx).jet w z =
              complexIndependentJet w parentB x -
                ∑ a ∈ T, complexIndependentJet w (formulaProd a) x := by
            rw [hUbJet w, hformExpand w]
          have hSumAll : ∑ a ∈ T, complexIndependentJet w (formulaProd a) x =
              ∑ a ∈ T.filter (fun a => a < c), complexIndependentJet w (formulaProd a) x +
                ∑ a ∈ T.filter (fun a => c ≤ a),
                  complexIndependentJet w (formulaProd a) x := by
            have hfilt : T.filter (fun a => ¬ a < c) = T.filter (fun a => c ≤ a) := by
              ext a
              simp only [Finset.mem_filter, not_lt]
            rw [← Finset.sum_filter_add_sum_filter_not T (fun a => a < c)
              (fun a => complexIndependentJet w (formulaProd a) x), hfilt]
          rw [hUbEq, hSumAll]
          ring
        rw [hJet]
        have hK : B.constant + extraConst sign ≤ Kapprox := by
          cases sign with
          | false => linarith [hextra_nonneg true]
          | true => linarith [hextra_nonneg false]
        calc
          ‖(Ub.evaluation idx).jet w z + ∑ a ∈ T.filter (fun a => c ≤ a),
              complexIndependentJet w (formulaProd a) x‖
            ≤ ‖(Ub.evaluation idx).jet w z‖ + ‖∑ a ∈ T.filter (fun a => c ≤ a),
                complexIndependentJet w (formulaProd a) x‖ := norm_add_le _ _
          _ ≤ B.constant * Real.exp (-(c - η₀) * Y) +
              extraConst sign * Real.exp (-(c - η₀) * Y) := add_le_add hUbBound hExtra
          _ = (B.constant + extraConst sign) * Real.exp (-(c - η₀) * Y) := by ring
          _ ≤ Kapprox * Real.exp (-(c - η₀) * Y) :=
              mul_le_mul_of_nonneg_right hK (Real.exp_nonneg _)
  }


/-- The background series approximates the background exponent; old form. Source: 04-calculus.tex:141–158,314–350. -/
theorem backgroundSeries_approx (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m)
    (hi : i.val + 1 < m) (l : Fin m) :
    ∀ η₀ : ℝ, 0 < η₀ → ∃ need : PacketRequest m n k b → ℝ → ℝ,
      (∀ (R : PacketRequest m n k b) (W K : ℝ), need (R.raiseSideWeight W) K = need R K) ∧
      (∀ (R : PacketRequest m n k b) c (hc : R.backstep ≤ c) K,
        need (R.withBackstep c hc) K = need R K) ∧
      ∀ (R : PacketRequest m n k b) (W : PacketRequest m n k b),
        (symbolDemand C i hi R).Refines W →
        ∀ (ι : Type) (A : ControlledPacketTests F b W ι)
          (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E) (K : ℝ),
          PacketLabelGrowth A E (symbolDemand C i hi R) K → need R K ≤ R.minimumSideWeight →
          ∀ t ∈ bandTransitions i R,
            BandApprox A E (fun a sign z => repValue ((C.backgroundAtlas l).raw sign ⟨i.castSucc, 0⟩)
                ((E a).lift sign i) ((A.test a).input z))
              (backgroundSeries C D i hi l) (wordBound R + 1) η₀ (t.budget + 1) := by
  intro η₀ hη₀
  obtain ⟨need, a, b', -, c⟩ := backgroundSeries_approx_items C D i hi l η₀ hη₀
  exact ⟨need, a, b', c⟩

end Hilbert16.OwningSymbols
