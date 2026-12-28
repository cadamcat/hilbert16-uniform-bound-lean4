import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.UniformBoundsStartRestriction
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.CostLoss
import Hilbert16.CleanRoom.Calculus.FormulaGerms
import Hilbert16.CleanRoom.Calculus.MemberPoints
import Hilbert16.CleanRoom.Calculus.OwnSize
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.PlaceReads
import Hilbert16.CleanRoom.Calculus.PlainFamily
import Hilbert16.CleanRoom.Calculus.SolvedTransition
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.PacketCalculus.MonomialFormula
/-! # The raw functions and the transitions which an old answer pays

On one family let an old packet have differentiated bounds, and let its labels grow at one constant which is known before the
family. Then at every point of a band off the earlier collars its requested raw functions have one representative with these
derivatives and with defects below those of the band. On the owning fringe its requested transitions are bounded in
representatives. The same holds for its backgrounds.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–158,280–306`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.CleanRoom.ScaleLoss
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-! ### Raw functions -/

/-- The raw functions of an atlas at some labels, at all points of a family below the sides and off the earlier collars: derivatives
below the exponential of a multiple of the size of the band, defects below a multiple of those of the band.
Source: `03-separation.tex:115–205`; `04-calculus.tex:59–71,95–127`. -/
def RawsPaid (A : ControlledPacketTests F b R ι) (mark : ι → Bool → Fin m → Tag) (V : PacketAtlas Tag F n b)
    (Y : Finset (Bool × PacketLabel m)) (d : ℕ) (H : RateThreshold m) (κ K p : ℝ) : Prop :=
  ∀ i sign (j : Fin m) (α : Space j.val), (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ Y →
    ∀ z ∈ (A.test i).admittedRegion H sign j .band, OffCollars (A.test i).geometry sign j z →
      LiftedBound (V.raw sign ⟨j.castSucc, α⟩) (mark i sign j) ((A.test i).input z) d
        (Real.exp (κ * ownSize (A.test i) sign j z)) (K * defectSize ((A.test i).geometry.determination sign j) j p z)

variable {A : ControlledPacketTests F b R ι}

theorem ownSize_pos (T : PacketTest F n b R) {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) :
    0 < ownSize T sign j z := (T.geometry.scale_re_positive le_rfl hz).trans_le (scale_le_ownSize _ _ _ _)

theorem RawsPaid.mono {mark : ι → Bool → Fin m → Tag} {V : PacketAtlas Tag F n b} {Y Y' : Finset (Bool × PacketLabel m)} {d d' : ℕ}
    {H H' : RateThreshold m} {κ κ' K K' p p' : ℝ} (h : RawsPaid A mark V Y d H κ K p) (sub : Y' ⊆ Y) (le : d' ≤ d)
    (weaker : ∀ i u, H'.Ready (A.test i).path u → H.Ready (A.test i).path u) (hκ : κ ≤ κ') (K0 : 0 ≤ K) (hK : K ≤ K') (hp : p' ≤ p) :
    RawsPaid A mark V Y' d' H' κ' K' p' := fun i sign j α asked z hz clear => by
  have room := BandRoom.belowSide_subset_domain _ hz.1
  refine (h i sign j α (sub asked) z ⟨hz.1, hz.2.1, weaker i _ hz.2.2⟩ clear).mono le ?_ ?_
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ (ownSize_pos _ room).le)
  · exact mul_le_mul hK (defectSize_anti room hp) (defectSize_nonneg _ _ _ _) (K0.trans hK)

section Payers

variable {C : PacketCore Tag F n b} {E : ∀ i, PacketEvaluation C (A.test i)} (B : UniformPacketBounds A E) {Q : PacketRequest m n k b}
  (refines : Q.Refines R) {H₁ : RateThreshold m} {κ : ℝ} (grow : PacketLabelGrowthAt A E Q H₁ κ) {d : ℕ}
  (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ d → w ∈ Q.derivatives)

include refines words in
/-- The defects of a requested object at a point off the earlier collars. Source: `03-separation.tex:174–205`. -/
theorem object_defects {i : ι} {sign : Bool} {j : Fin m} {a : PacketAtom C} (asked : RequestedSourceObject R sign j a) {z : ℂ}
    (room : z ∈ ((A.test i).geometry.room sign j).domain) (ready : B.threshold.Ready (A.test i).path z.re)
    (region : z ∈ (A.test i).sourceRegion B.threshold sign j a) (clear : OffCollars (A.test i).geometry sign j z) :
    z ∈ a.domain (E i) ∧ ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ d → ∀ c,
      ‖liftedDefect (a.evaluation (E i)) w (.independent c) z‖ ≤ B.sourceCount * B.constant *
        defectSize ((A.test i).geometry.determination sign j) j (B.sourcePrecision * B.sourcePrecision) z := by
  have all (w : List (ComplexDerivativeSlot (n + k))) (hw : w.length ≤ d) : w ∈ R.derivatives := refines.2.2.1 (words w hw)
  refine ⟨(B.sources i sign j _ asked [] (all [] (Nat.zero_le _)) .path).atom_domain region, fun w hw c => ?_⟩
  have sum := (B.sources i sign j _ asked w (all w hw) (.independent c)).exact_sum z region
  rw [mul_assoc]
  refine (congrArg norm sum).trans_le (sum_sources_le (mul_nonneg B.constant_positive.le (defectSize_nonneg _ _ _ _))
    (B.source_count i sign j _ asked w (all w hw) (.independent c)) fun q => ?_)
  exact source_le _ B.sourcePrecision_positive (B.source_precision i sign j _ asked w (all w hw) (.independent c) q)
    (B.source_cost_lower i sign j _ asked w (all w hw) (.independent c) q)
    (B.source_prefactor i sign j _ asked w (all w hw) (.independent c) q) room ready clear

include refines grow words in
/-- The raw functions of the packet itself. Source: `03-separation.tex:93–205`; `04-calculus.tex:59–71,95–127`. -/
theorem raws_of_bounds {Y : Finset (Bool × PacketLabel m)} (labels : Y ⊆ Q.labels) :
    RawsPaid A (fun i => (E i).lift) C.toPacketAtlas Y d ⟨B.threshold.comparisons ++ H₁.comparisons⟩ κ (B.sourceCount * B.constant)
      (B.sourcePrecision * B.sourcePrecision) := fun i sign j α asked z hz clear => by
  obtain ⟨readyB, readyG⟩ := (RateThreshold.ready_append B.threshold H₁).mp hz.2.2
  have demand : (A.test i).MainDemandAt Q sign ⟨j.castSucc, α⟩ z := Or.inl ⟨j, α, rfl, labels asked, hz.1⟩
  have demandR : (A.test i).MainDemandAt R sign ⟨j.castSucc, α⟩ z := Or.inl ⟨j, α, rfl, refines.1 (labels asked), hz.1⟩
  obtain ⟨inside, defects⟩ := object_defects B refines words (a := .raw sign ⟨j.castSucc, α⟩)
    (Or.inl ⟨α, rfl, Or.inl (refines.1 (labels asked))⟩) (BandRoom.belowSide_subset_domain _ hz.1) readyB
    ⟨⟨hz.1, hz.2.1, readyB⟩, demandR⟩ clear
  change LiftedBound _ ((E i).lift sign j) _ _ _ _
  rw [← (E i).raw_lift sign j α]
  refine LiftedBound.of_evaluation ((E i).raw sign ⟨j.castSucc, α⟩) inside (fun w hw => norm_le_of_logPlus ?_) defects
  classical
  by_cases fringe : z ∈ ((A.test i).geometry.room sign j).fringe
  · rw [ownSize_fringe _ fringe]
    exact grow.side_growth i sign j α w (words w hw) z ⟨fringe, hz.2.1, readyG⟩ demand
  · refine (grow.raw_growth i sign j α w (words w hw) z ⟨⟨hz.1, hz.2.1, readyG⟩, demand⟩).trans_eq ?_
    rw [ownSize, ite_eq_right fringe, mul_add]

/-- The use of a label of a background on its own band. -/
def bandUse (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) : PacketDomainUse m :=
  { sign := sign, label := ⟨j.castSucc, α⟩, backgroundNode := some l, owner := j, region := .band }

include refines grow words in
/-- The raw functions of a background. Source: `04-calculus.tex:59–71,95–127,141–158`. -/
theorem background_raws_of_bounds (l : Fin m) {Y : Finset (Bool × PacketLabel m)}
    (uses : ∀ sign (j : Fin m) (α : Space j.val), (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ Y → bandUse l sign j α ∈ Q.domainUses) :
    RawsPaid A (fun i => (E i).lift) (C.backgroundAtlas l) Y d ⟨B.threshold.comparisons ++ H₁.comparisons⟩ κ (B.sourceCount * B.constant)
      (B.sourcePrecision * B.sourcePrecision) := fun i sign j α asked z hz clear => by
  obtain ⟨readyB, readyG⟩ := (RateThreshold.ready_append B.threshold H₁).mp hz.2.2
  have use := uses sign j α asked
  have demand : (A.test i).BackgroundDemandAt Q l sign ⟨j.castSucc, α⟩ z := ⟨_, use, rfl, rfl, rfl, Or.inl rfl, hz.1⟩
  have demandR : (A.test i).BackgroundDemandAt R l sign ⟨j.castSucc, α⟩ z := ⟨_, refines.2.2.2.1 _ use, rfl, rfl, rfl, Or.inl rfl, hz.1⟩
  have label : RequestedBackgroundLabel Q sign j α l := ⟨_, use, rfl, rfl, rfl, Or.inl rfl⟩
  obtain ⟨inside, defects⟩ := object_defects B refines words (a := .backgroundRaw l sign ⟨j.castSucc, α⟩)
    (Or.inr (Or.inr ⟨l, α, rfl, _, refines.2.2.2.1 _ use, rfl, rfl, rfl, Or.inl rfl⟩)) (BandRoom.belowSide_subset_domain _ hz.1) readyB
    ⟨⟨hz.1, hz.2.1, readyB⟩, demandR⟩ clear
  change LiftedBound _ ((E i).lift sign j) _ _ _ _
  rw [← (E i).backgroundRaw_lift l sign j α]
  refine LiftedBound.of_evaluation ((E i).backgroundRaw l sign ⟨j.castSucc, α⟩) inside (fun w hw => norm_le_of_logPlus ?_) defects
  classical
  by_cases fringe : z ∈ ((A.test i).geometry.room sign j).fringe
  · rw [ownSize_fringe _ fringe]
    exact grow.background_raw_side i sign j α l label w (words w hw) z fringe ⟨hz.2.1, readyG⟩ demand
  · refine (grow.background_raw_growth i sign j α l label w (words w hw) z hz.1 ⟨hz.2.1, readyG⟩ demand).trans_eq ?_
    rw [ownSize, ite_eq_right fringe, mul_add]

end Payers

/-! ### Transitions -/

/-- A transition of one label at one point, in representatives: the derivatives of the parent without finitely many extracted children
are below a number. Source: `04-calculus.tex:95–109,280–306`. -/
def StepAt {N : ℕ} (parent : LiftedFunction Tag N) (child : ℝ → LiftedFunction Tag N) (log : LiftedFunction Tag N) (terms : Finset ℝ)
    (L L' : Tag) (x : ComplexSpace N) (d : ℕ) (M : ℝ) : Prop :=
  ∃ (r : RepresentativeAt parent L x) (s : ∀ a : terms, RepresentativeAt (child a.val) L' x) (f : RepresentativeAt log L x),
    ∀ w : List (ComplexDerivativeSlot N), w.length ≤ d →
      ‖complexIndependentJet w (fun y => parent.value r.representative y -
        ∑ a : terms, Complex.exp (-(a.val : ℂ) * Complex.exp (log.value f.representative y)) *
          (child a.val).value (s a).representative y) x‖ ≤ M

theorem StepAt.mono {N : ℕ} {parent : LiftedFunction Tag N} {child : ℝ → LiftedFunction Tag N} {log : LiftedFunction Tag N}
    {terms : Finset ℝ} {L L' : Tag} {x : ComplexSpace N} {d d' : ℕ} {M M' : ℝ} (h : StepAt parent child log terms L L' x d M)
    (le : d' ≤ d) (hM : M ≤ M') : StepAt parent child log terms L L' x d' M' := by
  obtain ⟨r, s, f, bound⟩ := h
  exact ⟨r, s, f, fun w hw => (bound w (hw.trans le)).trans hM⟩

theorem representative_germ {N : ℕ} {g : LiftedFunction Tag N} {L : Tag} {x : ComplexSpace N} (r s : RepresentativeAt g L x) :
    g.value r.representative =ᶠ[𝓝 x] g.value s.representative := by
  filter_upwards [((g.domain_open r.representative).inter (g.domain_open s.representative)).mem_nhds ⟨r.contains, s.contains⟩] with y hy
  exact g.overlap _ _ (r.same_lift.trans s.same_lift.symm) hy

/-- An evaluated remainder gives the transition in representatives. Source: `04-calculus.tex:101–109,280–304`. -/
theorem stepAt_of_formula {C : PacketCore Tag F n b} {T : PacketTest F n b R} {E : PacketEvaluation C T} {p L : PacketAtom C}
    {c : ℝ → PacketAtom C} {terms : Finset ℝ} {D : Set ℂ} (V : FormulaEvaluation E (remainderFormula p L c terms) D) {z : ℂ} (hz : z ∈ D)
    {τ τ' : Tag} (tp : (p.evaluation E).lift = τ) (tL : (L.evaluation E).lift = τ) (tc : ∀ a ∈ terms, ((c a).evaluation E).lift = τ')
    (here : z ∈ L.domain E) {d : ℕ} {M : ℝ} (bound : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ d → ‖V.jet w z‖ ≤ M) :
    StepAt p.function (fun a => (c a).function) L.function terms τ τ' (T.input z) d M := by
  classical
  subst tp
  have hp : p ∈ (remainderFormula p L c terms).atoms := List.mem_append_left _ (List.mem_singleton_self p)
  have hc (a : ℝ) (ha : a ∈ terms) : c a ∈ (remainderFormula p L c terms).atoms :=
    List.mem_append_right _ (List.mem_append_right _ ((Hilbert16.PacketCalculus.formula_sum_atoms _ _).mpr
      ⟨_, List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩, by simp [remainderTerm, PacketFormula.atoms]⟩))
  obtain ⟨r⟩ := atom_representative p (V.atom_domains p hp hz)
  obtain ⟨f⟩ := atom_representative L here
  have each (a : terms) : Nonempty (RepresentativeAt (c a.val).function τ' (T.input z)) := by
    rw [← tc a.val a.property]
    exact atom_representative (c a.val) (V.atom_domains _ (hc a.val a.property) hz)
  let s (a : terms) := (each a).some
  refine ⟨r, s, ⟨f.representative, f.contains, f.same_lift.trans tL⟩, fun w hw => (le_of_eq ?_).trans (bound w hw)⟩
  let fc : ℝ → ComplexSpace (n + k) → ℂ := fun a => if h : a ∈ terms then (c a).function.value (s ⟨a, h⟩).representative else 0
  rw [remainder_jet V hz (fp := p.function.value r.representative) (fL := L.function.value f.representative) (fc := fc)
    (fun r' => representative_germ r' r) (fun f' => representative_germ f' f) (fun a ha s' => ?_) w]
  · refine congrArg (fun g : ComplexSpace (n + k) → ℂ => ‖complexIndependentJet w g (T.input z)‖) (funext fun y => ?_)
    refine congrArg (p.function.value r.representative y - ·) ?_
    rw [← Finset.sum_coe_sort terms]
    refine Finset.sum_congr rfl fun a _ => congrArg (fun v : ℂ =>
      Complex.exp (-(a.val : ℂ) * Complex.exp (L.function.value f.representative y)) * v) ?_
    change _ = (if h : a.val ∈ terms then (c a.val).function.value (s ⟨a.val, h⟩).representative else 0) y
    rw [dite_eq_left a.property]
  · have e : fc a = (c a).function.value (s ⟨a, ha⟩).representative := dite_eq_left ha
    rw [e]
    exact representative_germ ⟨s'.representative, s'.contains, s'.same_lift.trans (tc a ha)⟩ (s ⟨a, ha⟩)

/-- The terms of a truncation, or its nonnegative ones. -/
def keptTerms (trim : Bool) (T : Finset ℝ) : Finset ℝ := if trim then T.filter (0 ≤ ·) else T

/-- The transitions of an atlas at the clear points of a family above the good contour of the owning band, with truncations whose terms
lie below one more than the budget. When the terms are trimmed the negative ones are deleted.
Source: `03-separation.tex:132–147`; `04-calculus.tex:95–109,280–306,494–537`. -/
def StepsPaid (A : ControlledPacketTests F b R ι) (mark next : ι → Bool → Fin m → Tag) (log : Bool → Fin m → LiftedFunction Tag (n + k))
    (V : PacketAtlas Tag F n b) (trim : Bool) (Z : List (TransitionRequest m)) (d : ℕ) (H : RateThreshold m) (K : ℝ) : Prop :=
  ∀ i, ∀ t ∈ Z, ∀ z, ClearPoint (A.test i) t.sign t.band z → ((A.test i).geometry.room t.sign t.band).good z.re < signedHeight t.sign z →
    ForwardTarget A H i z → ∃ T : PrefixTruncation V.tree t.sign t.band t.prefixValues t.budget, (∀ a ∈ T.terms, a < max 0 t.budget + 1) ∧
      StepAt (V.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩) (fun a => V.raw t.sign (PacketLabel.child t.band t.prefixValues a))
        (log t.sign t.band) (keptTerms trim T.terms) (mark i t.sign t.band) (next i t.sign t.band) ((A.test i).input z) d
        (K * Real.exp (-t.budget * (((A.test i).geometry.determination t.sign t.band).scale t.band z).re))

theorem StepsPaid.mono {mark next : ι → Bool → Fin m → Tag} {log : Bool → Fin m → LiftedFunction Tag (n + k)} {V : PacketAtlas Tag F n b}
    {trim : Bool} {Z Z' : List (TransitionRequest m)} {d d' : ℕ} {H H' : RateThreshold m} {K K' : ℝ}
    (h : StepsPaid A mark next log V trim Z d H K) (sub : ∀ t ∈ Z', t ∈ Z) (le : d' ≤ d)
    (weaker : ∀ i u, H'.Ready (A.test i).path u → H.Ready (A.test i).path u) (hK : K ≤ K') :
    StepsPaid A mark next log V trim Z' d' H' K' := fun i t ht z clear high target => by
  obtain ⟨T, small, step⟩ := h i t (sub t ht) z clear high ⟨target.1, target.2.1, weaker i _ target.2.2⟩
  exact ⟨T, small, step.mono le (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le)⟩

/-- A clear point above the own good contour is on the owning fringe. -/
theorem fringe_of_clear {T : PacketTest F n b R} {sign : Bool} {j : Fin m} {z : ℂ} (clear : ClearPoint T sign j z)
    (high : (T.geometry.room sign j).good z.re < signedHeight sign z) : z ∈ (T.geometry.room sign j).fringe :=
  ⟨clear.usable.1, by linarith [(T.geometry.room sign j).collar_positive z.re clear.usable.1.1], clear.usable.2⟩

section Steps

variable {C : PacketCore Tag F n b} {E : ∀ i, PacketEvaluation C (A.test i)} {d : ℕ}
  (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ d → w ∈ R.derivatives)

include words in
/-- The transitions of the packet itself. Source: `03-separation.tex:132–147`; `04-calculus.tex:95–109,280–306`. -/
theorem steps_of_bounds (B : UniformPacketBounds A E) : StepsPaid A (fun i => (E i).lift) (fun i => nextLift (E i))
    (fun sign j => C.logarithm sign j j) C.toPacketAtlas false R.transitions d B.threshold B.constant := fun i t ht z clear high target => by
  have fringe := fringe_of_clear clear high
  have region : z ∈ (A.test i).admittedRegion B.threshold t.sign t.band .fringe := ⟨fringe, target.1, target.2.2⟩
  let U := B.transition t ht
  refine ⟨U.truncation, U.truncation_terms, ?_⟩
  exact stepAt_of_formula (p := .raw t.sign ⟨t.band.castSucc, t.prefixValues⟩) (L := .logarithm t.sign t.band t.band)
    (c := fun a => .raw t.sign (PacketLabel.child t.band t.prefixValues a)) (U.evaluation i) region
    ((E i).raw_lift _ _ _) ((E i).logarithm_lift _ _ _) (fun a _ => raw_nextLift (E i) _ _ _ a) fringe.1
    fun w hw => U.estimate i w (words w hw) z region

include words in
/-- The transitions of a background: at the zero prefix, and at the other prefixes with a use on their band.
Source: `04-calculus.tex:95–109,141–158,280–306`. -/
theorem background_steps_of_bounds (B : DifferentiatedPacketBounds A E) (l : Fin m) {Z : List (TransitionRequest m)}
    (sub : ∀ t ∈ Z, t ∈ R.transitions) (uses : ∀ t ∈ Z, t.prefixValues ≠ 0 → bandUse l t.sign t.band t.prefixValues ∈ R.domainUses) :
    StepsPaid A (fun i => (E i).lift) (fun i => nextLift (E i)) (fun sign j => C.logarithm sign j j) (C.backgroundAtlas l) false Z d
      B.threshold B.constant := fun i t ht z clear high target => by
  have fringe := fringe_of_clear clear high
  have region : z ∈ (A.test i).admittedRegion B.threshold t.sign t.band .fringe := ⟨fringe, target.1, target.2.2⟩
  by_cases zero : t.prefixValues = 0
  · have at' : t.Matches t.sign t.band 0 := ⟨rfl, by rw [zero]⟩
    let U := B.background_transition l t.sign t.band t (sub t ht) at'
    have step := stepAt_of_formula (p := .background t.sign t.band l) (L := .logarithm t.sign t.band t.band)
      (c := fun a => .backgroundRaw l t.sign (PacketLabel.child t.band 0 a)) (U.evaluation i) region
      ((E i).background_lift _ _ _) ((E i).logarithm_lift _ _ _) (fun a _ => backgroundRaw_nextLift (E i) l _ _ _ a) fringe.1
      fun w hw => U.estimate i w (words w hw) z region
    have same : (PacketAtom.background t.sign t.band l : PacketAtom C).function = (C.backgroundAtlas l).raw t.sign ⟨t.band.castSucc, 0⟩ :=
      C.background_raw_identity t.sign t.band l
    rw [same] at step
    rw [zero]
    exact ⟨U.truncation, U.truncation_terms, step⟩
  · let U := B.background_label_transition l t.sign t.band t.prefixValues t (sub t ht) zero
      ⟨⟨rfl, rfl⟩, _, uses t ht zero, rfl, rfl, rfl, rfl, Or.inl rfl⟩
    refine ⟨U.truncation, U.truncation_terms, ?_⟩
    exact stepAt_of_formula (p := .backgroundRaw l t.sign ⟨t.band.castSucc, t.prefixValues⟩) (L := .logarithm t.sign t.band t.band)
      (c := fun a => .backgroundRaw l t.sign (PacketLabel.child t.band t.prefixValues a)) (U.evaluation i) region
      ((E i).backgroundRaw_lift _ _ _ _) ((E i).logarithm_lift _ _ _) (fun a _ => backgroundRaw_nextLift (E i) l _ _ _ a) fringe.1
      fun w hw => U.estimate i w (words w hw) z region

end Steps

#print axioms RawsPaid.mono
#print axioms stepAt_of_formula
#print axioms steps_of_bounds
#print axioms background_steps_of_bounds
#print axioms raws_of_bounds
#print axioms background_raws_of_bounds

end Hilbert16.CleanRoom.Series
