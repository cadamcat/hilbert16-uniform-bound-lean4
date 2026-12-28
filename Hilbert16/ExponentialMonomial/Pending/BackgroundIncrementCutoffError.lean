import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.AtlasChildSeries
import Hilbert16.ExponentialMonomial.DisplayedFactorTransitionData
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Pending.AtlasChildSeriesJets
import Hilbert16.ExponentialMonomial.Pending.BackgroundPositiveRoomJet
import Hilbert16.ExponentialMonomial.Pending.BackgroundTailWeighted
import Hilbert16.ExponentialMonomial.Pending.CoreChildrenActualTruncation
import Hilbert16.ExponentialMonomial.Pending.PointTaylorRoom
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Actual positive background increments at every shallower cutoff -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open Hilbert16.PacketCalculus.SourceAlgebra
open scoped BigOperators
open Classical

private theorem sum_atoms_mem {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {fs : List (PacketFormula C)}
    {f : PacketFormula C} {a : PacketAtom C} (hf : f ∈ fs) (ha : a ∈ f.atoms) :
    a ∈ (PacketFormula.sum fs).atoms := by
  induction fs with
  | nil => cases hf
  | cons g gs ih =>
    rcases List.mem_cons.mp hf with hfg | hgs
    · subst hfg
      simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.atoms]
      exact List.mem_append_left _ ha
    · simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.atoms]
      exact List.mem_append_right _ (ih hgs)

private theorem mem_atoms_sum {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (a : PacketAtom C)
    (fs : List (PacketFormula C)) :
    a ∈ (PacketFormula.sum fs).atoms ↔ ∃ f ∈ fs, a ∈ f.atoms := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.atoms]
  | cons f fs ih =>
    change a ∈ f.atoms ++ (PacketFormula.sum fs).atoms ↔ _
    simp only [List.mem_append, ih, List.mem_cons, exists_eq_or_imp]

private def backgroundTransitionTerm {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (l : Fin m) (sign : Bool) (j : Fin m) (t : ℝ) : PacketFormula C :=
  .mul
    (.exp (.mul (.constant (-(t : ℂ)))
      (.exp (.atom (.logarithm sign j j)))))
    (.atom (.backgroundRaw l sign (PacketLabel.child j 0 t)))

private theorem backgroundTransition_eq {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (l : Fin m) (sign : Bool) (j : Fin m) (terms : List ℝ) :
    PacketFormula.backgroundTransition l sign j terms =
      PacketFormula.sub (.atom (.background sign j l))
        (PacketFormula.sum (terms.map (backgroundTransitionTerm C l sign j))) := rfl

private theorem backgroundTransitionTerm_child_mem {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (l : Fin m) (sign : Bool) (j : Fin m) (t : ℝ) :
    PacketAtom.backgroundRaw (C := C) l sign (PacketLabel.child j 0 t) ∈
      (backgroundTransitionTerm C l sign j t).atoms := by
  simp [backgroundTransitionTerm, PacketFormula.atoms]

private theorem backgroundTransition_child_mem {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (l : Fin m) (sign : Bool) (j : Fin m) (terms : List ℝ)
    {t : ℝ} (ht : t ∈ terms) :
    PacketAtom.backgroundRaw (C := C) l sign (PacketLabel.child j 0 t) ∈
      (PacketFormula.backgroundTransition (C := C) l sign j terms).atoms := by
  rw [backgroundTransition_eq]
  have hsum : PacketAtom.backgroundRaw (C := C) l sign (PacketLabel.child j 0 t) ∈
      (PacketFormula.sum (terms.map (backgroundTransitionTerm C l sign j))).atoms :=
    (mem_atoms_sum _ _).mpr
      ⟨_, List.mem_map_of_mem ht, backgroundTransitionTerm_child_mem l sign j t⟩
  simp only [PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms, List.nil_append]
  exact List.mem_append_right _ hsum

private theorem backgroundTransition_child_fringe {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {Q : PacketRequest m n k b} {T : PacketTest F n b Q}
    (E : PacketEvaluation C T) (l : Fin m) (sign : Bool) (j : Fin m)
    (children : List ℝ) {D : Set ℂ}
    (V : FormulaEvaluation E (PacketFormula.backgroundTransition l sign j children) D)
    {a : ℝ} (ha : a ∈ children) :
    D ⊆ E.backgroundRawDomain l sign (PacketLabel.child j (0 : Space j.val) a) := by
  intro z hz
  simpa [PacketAtom.domain] using
    V.atom_domains _ (backgroundTransition_child_mem (C := C) l sign j children ha) hz

private theorem castSucc_child_label {m : ℕ} (j : Fin m) (hnext : j.val + 1 < m) (a : ℝ) :
    (⟨(⟨j.val + 1, hnext⟩ : Fin m).castSucc,
        Fin.snoc (0 : Space j.val) a⟩ : PacketLabel m) =
      PacketLabel.child j (0 : Space j.val) a := by
  simp only [PacketLabel.child, Sigma.mk.inj_iff]
  exact ⟨Fin.ext rfl, HEq.rfl⟩

private theorem atlasChildSeries_value_sum {m d : ℕ} (l : Fin m) (α : Space d)
    (children : Finset ℝ) (v : TermValuation m (d + 1)) (Z : ℂ) :
    TaylorSeries.value v Z (atlasChildSeries l α children) =
      ∑ a ∈ children, TaylorSeries.weight Z a *
        (TaylorTerm.factor l (Fin.snoc α a)).value v := by
  simp only [atlasChildSeries, TaylorSeries.value, List.map_map, Function.comp_def,
    Finset.sum_map_toList]

private theorem backgroundIncrement_value_sum {m d : ℕ} (K : BandChildren m d) (l : Fin m)
    (v : TermValuation m (d + 1)) (Z : ℂ) :
    TaylorSeries.value v Z (BandExpansion.backgroundIncrement K l) =
      ∑ a ∈ (K.kids l (0 : Space d)).filter (fun a => 0 < a),
        TaylorSeries.weight Z a *
          (TaylorTerm.factor l (Fin.snoc (0 : Space d) a)).value v := by
  let s : Finset ℝ := K.kids l (0 : Space d)
  let p : ℝ → Prop := fun a => 0 < a
  let f : ℝ → ℂ := fun a =>
    TaylorSeries.weight Z a * (TaylorTerm.factor l (Fin.snoc (0 : Space d) a)).value v
  have hfilt : (s.toList.filter (fun a => decide (p a)) : Multiset ℝ) = (s.filter p).val := by
    rw [← Multiset.filter_coe, Finset.coe_toList, ← Finset.filter_val]
  unfold BandExpansion.backgroundIncrement TaylorSeries.value
  rw [List.map_map]
  change ((s.toList.filter (fun a => decide (p a))).map f).sum = ∑ a ∈ s.filter p, f a
  rw [Finset.sum_eq_multiset_sum, ← hfilt, Multiset.map_coe, Multiset.sum_coe]

private theorem factor_value_factor {m d : ℕ} (v : TermValuation m d)
    (l : Fin m) (α : Space d) :
    (TaylorTerm.factor l α).value v = v.factor (l, α) := by
  simp [TaylorTerm.factor, TaylorTerm.value, Finset.sum_const_zero,
    Complex.exp_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, one_mul]

private theorem mem_atlasChildFactor {m d : ℕ} (l : Fin m) (α : Space d)
    (children : Finset ℝ) (f : Fin m × Space (d + 1)) :
    f ∈ termFactors (atlasChildTerms l α children) ↔
      ∃ a ∈ children, f = (l, Fin.snoc α a) := by
  constructor
  · intro hf
    unfold termFactors at hf
    rw [List.mem_toFinset, List.mem_flatMap] at hf
    rcases hf with ⟨τ, hτ, hfτ⟩
    simp only [atlasChildTerms, atlasChildSeries, List.map_map, Function.comp_def,
      List.mem_map] at hτ
    rcases hτ with ⟨a, ha, rfl⟩
    simp only [TaylorTerm.factor, List.mem_singleton] at hfτ
    exact ⟨a, Finset.mem_toList.mp ha, hfτ⟩
  · rintro ⟨a, ha, rfl⟩
    apply mem_termFactors (τ := TaylorTerm.factor l (Fin.snoc α a))
    · simp only [atlasChildTerms, atlasChildSeries, List.map_map, Function.comp_def,
        List.mem_map, Finset.mem_toList]
      exact ⟨a, ha, rfl⟩
    · simp [TaylorTerm.factor]

private theorem exp_deep_le_cutoff {M L u : ℝ} (hL : L ≤ M) (hu : 0 ≤ u) :
    Real.exp (-M * u) ≤ Real.exp (-(L - (1 / 2 : ℝ)) * u) := by
  refine Real.exp_le_exp.mpr ?_
  have hhalf : (0 : ℝ) ≤ 1 / 2 := div_nonneg zero_le_one zero_le_two
  have hle : L - (1 / 2 : ℝ) ≤ M := le_trans (sub_le_self L hhalf) hL
  have hmul : (L - (1 / 2 : ℝ)) * u ≤ M * u := mul_le_mul_of_nonneg_right hle hu
  rw [neg_mul, neg_mul]
  exact neg_le_neg hmul

private theorem sub_sub_add (a b c : ℂ) : a - (b - c) = a - b + c := by
  ring

private theorem atlasChildSeries_contDiff {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {sign : Bool} {j : Fin m} (l : Fin m) (hnext : j.val + 1 < m)
    (terms : Finset ℝ) (s : CurrentRoom C sign j)
    (S : TaylorRoom C sign ⟨j.val + 1, hnext⟩
      (atlasChildTerms l (0 : Space j.val) terms))
    (J : Finset ℝ) (hJ : J ⊆ terms) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => TaylorSeries.value (S.valuation x) (s.scaleValue j x)
        (atlasChildSeries l (0 : Space j.val) J))
      (s.domain ∩ S.domain) := by
  let U := s.domain ∩ S.domain
  have hval : (fun x => TaylorSeries.value (S.valuation x) (s.scaleValue j x)
      (atlasChildSeries l (0 : Space j.val) J)) =
      fun x => ∑ a ∈ J, TaylorSeries.weight (s.scaleValue j x) a *
        (S.valuation x).factor (l, Fin.snoc (0 : Space j.val) a) := by
    funext x
    rw [atlasChildSeries_value_sum]
    refine Finset.sum_congr rfl ?_
    intro a _
    rw [factor_value_factor]
  rw [hval]
  refine ContDiffOn.sum ?_
  intro a ha
  have hmem : (l, Fin.snoc (0 : Space j.val) a) ∈
      termFactors (atlasChildTerms l (0 : Space j.val) terms) :=
    (mem_atlasChildFactor l (0 : Space j.val) terms _).mpr ⟨a, hJ ha, rfl⟩
  have hrewrite : (fun x => TaylorSeries.weight (s.scaleValue j x) a *
      (S.valuation x).factor (l, Fin.snoc (0 : Space j.val) a)) =
      fun x => TaylorSeries.weight (s.scaleValue j x) a *
        S.factorValue x ⟨(l, Fin.snoc (0 : Space j.val) a), hmem⟩ := by
    funext x
    simp [TaylorRoom.valuation, dite_eq_left hmem]
  rw [hrewrite]
  refine (ContDiffOn.cexp ?_).mul ?_
  · refine contDiffOn_const.mul ?_
    exact (s.scale_smooth j).mono (fun x hx => hx.1)
  · exact (S.factorValue_smooth ⟨(l, Fin.snoc (0 : Space j.val) a), hmem⟩).mono
      (fun x hx => hx.2)

/-- Choose the original transition's rooms before all cutoffs and words.
The exact core-child filter splits its positive finite expansion into shallow
children and the actual discarded tail. Transport both sums by the room-jet
identity, use the weighted-tail bound, and add the original deep remainder.
L<=N and ReZ>=0 put exp(-N*ReZ) below exp(-(L-1/2)*ReZ). Keep the SAME actual
P.truncation and complete valuation; no common-room premise escapes the result.
Source: 04-calculus.tex:141–158,291–308,315–346. -/
theorem displayedBackgroundIncrement_cutoff_error {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (K : ℝ) (hG : PacketLabelGrowth A E
      (displayedSourceRequest F C γ scaleCoeff scaleRep R) K)
    (hside : displayedSideNeed F C γ scaleCoeff R K ≤ Q.minimumSideWeight) :
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ u ∈ A.threshold.comparisons, e.1 = u.1) ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (hnext : t.band.val + 1 < m) (l : Fin m) (idx : ι) (z : ℂ),
        z ∈ ((A.test idx).geometry.room t.sign t.band).fringe →
        (A.test idx).InWindow B.threshold z.re → H.Ready (A.test idx).path z.re →
        let P := displayedBackgroundDeepTransition C γ scaleCoeff scaleRep h_src A E B t ht l
        ∃ (s : CurrentRoom C t.sign t.band)
          (S : TaylorRoom C t.sign ⟨t.band.val + 1, hnext⟩
            (atlasChildTerms l (0 : Space t.band.val) P.truncation.terms)),
          s.lift = (E idx).lift t.sign t.band ∧
          S.room.lift = (E idx).lift t.sign ⟨t.band.val + 1, hnext⟩ ∧
          (A.test idx).input z ∈ s.domain ∧ (A.test idx).input z ∈ S.domain ∧
          ∀ (L : ℝ), L ≤ max 0 t.budget + displayedTransitionDepth C γ t →
            ∀ word ∈ R.derivatives,
              ‖complexIndependentJet word (fun x =>
                (C.background t.sign t.band l).value (s.background l) x -
                (C.background t.sign ⟨t.band.val + 1, hnext⟩ l).value (S.room.background l) x -
                TaylorSeries.value (S.valuation x) (s.scaleValue t.band x)
                  (BandExpansion.backgroundIncrement
                    (coreChildren C t.sign t.band.val t.band.isLt L) l))
                ((A.test idx).input z)‖ ≤
                D * Real.exp (-(L - (1 / 2 : ℝ)) *
                  (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re) := by
  obtain ⟨H, D0, hD0, hHcmp, htail⟩ :=
    displayedBackgroundTail_weighted_bound C γ scaleCoeff scaleRep h_src A E B K hG hside
  refine ⟨H, D0 + B.constant, add_nonneg hD0 B.constant_positive.le, hHcmp, ?_⟩
  intro t ht hnext l idx z hz hBready hHready
  dsimp
  set P := displayedBackgroundDeepTransition C γ scaleCoeff scaleRep h_src A E B t ht l
  have hzDom : z ∈ ((A.test idx).geometry.room t.sign t.band).domain := by
    have hz' := hz
    simp only [BandRoom.fringe, Set.mem_sep_iff] at hz'
    exact hz'.1
  have hzNext : z ∈ ((A.test idx).geometry.room t.sign ⟨t.band.val + 1, hnext⟩).domain :=
    (A.test idx).geometry.fringe_overlap t.sign t.band hnext hz
  obtain ⟨s, hxs, hs, -, -⟩ := exists_band_room (E idx) t.sign t.band hzDom
  have hfac : ∀ f ∈ termFactors
      (atlasChildTerms l (0 : Space t.band.val) P.truncation.terms),
      z ∈ (E idx).backgroundRawDomain f.1 t.sign
        ⟨(⟨t.band.val + 1, hnext⟩ : Fin m).castSucc, f.2⟩ := by
    intro f hf
    obtain ⟨a, ha, rfl⟩ :=
      (mem_atlasChildFactor l (0 : Space t.band.val) P.truncation.terms f).mp hf
    have hzRaw := backgroundTransition_child_fringe (E idx) l t.sign t.band
      P.truncation.terms.toList (P.evaluation idx) (Finset.mem_toList.mpr ha) ⟨hz, hBready⟩
    exact (castSucc_child_label t.band hnext a).symm ▸ hzRaw
  obtain ⟨S, hxS, hS⟩ := exists_pointTaylorRoom (E idx) t.sign ⟨t.band.val + 1, hnext⟩
    (atlasChildTerms l (0 : Space t.band.val) P.truncation.terms) hzNext hfac
  refine ⟨s, S, hs, hS, hxs, hxS, ?_⟩
  intro L hL word hword
  let N : ℝ := max 0 t.budget + displayedTransitionDepth C γ t
  let terms : Finset ℝ := P.truncation.terms
  let pos : Finset ℝ := terms.filter (fun a => 0 < a)
  let shallow : Finset ℝ := (terms.filter (fun a => a < L)).filter (fun a => 0 < a)
  let tail : Finset ℝ := terms.filter (fun a => L ≤ a ∧ 0 < a)
  let next : Fin m := ⟨t.band.val + 1, hnext⟩
  let U : Set (ComplexSpace (n + k)) := s.domain ∩ S.domain
  have hU : IsOpen U := s.domain_open.inter S.domain_open
  have hunion : shallow ∪ tail = pos := by
    ext a
    simp only [shallow, tail, pos, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨⟨hmem, hlt⟩, hpos⟩ | ⟨hmem, hge, hpos⟩)
      · exact ⟨hmem, hpos⟩
      · exact ⟨hmem, hpos⟩
    · rintro ⟨hmem, hpos⟩
      by_cases hlt : a < L
      · exact Or.inl ⟨⟨hmem, hlt⟩, hpos⟩
      · exact Or.inr ⟨hmem, not_lt.mp hlt, hpos⟩
  have hdisj : Disjoint shallow tail := by
    refine Finset.disjoint_left.mpr ?_
    intro a ha hta
    simp only [shallow, tail, Finset.mem_filter] at ha hta
    exact (not_lt_of_ge hta.2.1) ha.1.2
  have hvalues : ∀ x, TaylorSeries.value (S.valuation x) (s.scaleValue t.band x)
      (BandExpansion.backgroundIncrement
        (coreChildren C t.sign t.band.val t.band.isLt L) l) =
      TaylorSeries.value (S.valuation x) (s.scaleValue t.band x)
        (atlasChildSeries l (0 : Space t.band.val) pos) -
      TaylorSeries.value (S.valuation x) (s.scaleValue t.band x)
        (atlasChildSeries l (0 : Space t.band.val) tail) := by
    intro x
    have hkids := coreChildren_eq_actualTruncation_filter C l t.sign t.band
      (0 : Space t.band.val) N L P.truncation hL
    have hshallow : ((coreChildren C t.sign t.band.val t.band.isLt L).kids l
        (0 : Space t.band.val)).filter (fun a => 0 < a) = shallow := by
      rw [hkids]
    rw [backgroundIncrement_value_sum, atlasChildSeries_value_sum, atlasChildSeries_value_sum,
      hshallow]
    refine eq_sub_of_add_eq ?_
    rw [← Finset.sum_union hdisj, hunion]
  let frem : ComplexSpace (n + k) → ℂ := fun x =>
    (C.background t.sign t.band l).value (s.background l) x -
    (C.background t.sign next l).value (S.room.background l) x -
    TaylorSeries.value (S.valuation x) (s.scaleValue t.band x)
      (atlasChildSeries l (0 : Space t.band.val) pos)
  let ftail : ComplexSpace (n + k) → ℂ := fun x =>
    TaylorSeries.value (S.valuation x) (s.scaleValue t.band x)
      (atlasChildSeries l (0 : Space t.band.val) tail)
  have hdecomp : (fun x =>
      (C.background t.sign t.band l).value (s.background l) x -
      (C.background t.sign next l).value (S.room.background l) x -
      TaylorSeries.value (S.valuation x) (s.scaleValue t.band x)
        (BandExpansion.backgroundIncrement
          (coreChildren C t.sign t.band.val t.band.isLt L) l)) =
      fun x => frem x + ftail x := by
    funext x
    rw [hvalues x, sub_sub_add]
  have hbg : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => (C.background t.sign t.band l).value (s.background l) x) U :=
    ((C.background t.sign t.band l).smooth (s.background l)).mono
      (fun x hx => ((s.mem_domain x).mp hx.1).2 l)
  have hnextbg : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => (C.background t.sign next l).value (S.room.background l) x) U :=
    ((C.background t.sign next l).smooth (S.room.background l)).mono
      (fun x hx => ((S.room.mem_domain x).mp ((S.mem_domain x).mp hx.2).1).2 l)
  have hposCd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => TaylorSeries.value (S.valuation x) (s.scaleValue t.band x)
        (atlasChildSeries l (0 : Space t.band.val) pos)) U :=
    atlasChildSeries_contDiff l hnext terms s S pos (Finset.filter_subset _ _)
  have htailCd : ContDiffOn ℝ (⊤ : ℕ∞) ftail U :=
    atlasChildSeries_contDiff l hnext terms s S tail (fun a ha => (Finset.mem_filter.mp ha).1)
  have hfrem : ContDiffOn ℝ (⊤ : ℕ∞) frem U := (hbg.sub hnextbg).sub hposCd
  have jetDiff {f : ComplexSpace (n + k) → ℂ}
      (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
      ∀ u y, y ∈ U → DifferentiableAt ℝ (complexIndependentJet u f) y := by
    intro u y hy
    exact ((independentJet_smooth hU hf u).contDiffAt (hU.mem_nhds hy)).differentiableAt
      (by simp)
  have hxU : (A.test idx).input z ∈ U := ⟨hxs, hxS⟩
  let u : ℝ := (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re
  have hu : 0 ≤ u := fringe_diagonal_real_nonneg idx t.sign t.band hz
  have hsub : tail ⊆ terms := fun a ha => (Finset.mem_filter.mp ha).1
  have hge : ∀ a ∈ tail, L ≤ a := fun a ha => (Finset.mem_filter.mp ha).2.1
  have hwordQ : word ∈ Q.derivatives := h_src.2.2.1 hword
  rw [hdecomp, complexIndependentJet_add_all word frem ftail U hU
    (jetDiff hfrem) (jetDiff htailCd) ((A.test idx).input z) hxU,
    ← backgroundTransition_positive_jet_eq_rooms l t.sign t.band N B.threshold B.constant P
      idx hnext ⟨hz, hBready⟩ s hs hxs S hS hxS word,
    atlasChildSeries_jet_eq_weighted_children l t.sign t.band N B.threshold B.constant P
      idx hnext ⟨hz, hBready⟩ s hs hxs S hS hxS tail hsub word]
  calc
    ‖(P.evaluation idx).jet word z +
        ∑ a ∈ tail, ((wordSplits word).map fun qp =>
          transitionWeightJet (E idx) t.sign t.band a qp.1 z *
            ((E idx).backgroundRaw l t.sign (PacketLabel.child t.band 0 a)).jet qp.2 z).sum‖
      ≤ ‖(P.evaluation idx).jet word z‖ +
        ‖∑ a ∈ tail, ((wordSplits word).map fun qp =>
          transitionWeightJet (E idx) t.sign t.band a qp.1 z *
            ((E idx).backgroundRaw l t.sign (PacketLabel.child t.band 0 a)).jet qp.2 z).sum‖ :=
        norm_add_le _ _
    _ ≤ B.constant * Real.exp (-N * u) + D0 * Real.exp (-(L - (1 / 2 : ℝ)) * u) :=
      add_le_add (P.estimate idx word hwordQ z ⟨hz, hBready⟩)
        (htail t ht hnext l L tail hsub hge idx word hword z hz hBready hHready)
    _ ≤ B.constant * Real.exp (-(L - (1 / 2 : ℝ)) * u) +
        D0 * Real.exp (-(L - (1 / 2 : ℝ)) * u) :=
      add_le_add (mul_le_mul_of_nonneg_left (exp_deep_le_cutoff hL hu)
        B.constant_positive.le) le_rfl
    _ = (D0 + B.constant) * Real.exp (-(L - (1 / 2 : ℝ)) * u) := by
      rw [← add_mul, add_comm]

end Hilbert16.ExponentialMonomial
