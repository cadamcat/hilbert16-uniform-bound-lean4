import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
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
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticBackgrounds
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSourceFamilies
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWeaken
/-! # The frame's part of the bounds of the analytic output

The output is evaluated on a family weakened to a smaller request with the same backstep and
Taylor order. Its backgrounds, background raws and the supported sources of its atoms other than
raws are the frame's, so the frame's bounds give the corresponding bounds of the output: coverage
of the background uses, growth of the background raws, bounded background jets, the joins and
fringes of the backgrounds, the background transitions, and the source decompositions of
backgrounds and background raws with their counts, precisions, prefactors and lower costs.
Source: `03-separation.tex:91–147,174–205`, `04-calculus.tex:46–77,95–158`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

/-! ## Weakening at the same backstep -/

section Weaken

variable {R O : PacketRequest m n k b} (h : R.Refines O) (hB : R.backstep = O.backstep)

theorem atom_lift_weaken {C' : PacketCore Tag F n b} {T : PacketTest F n b O}
    (E : PacketEvaluation C' T) (a : PacketAtom C') :
    (a.evaluation (E.weaken h)).lift = (a.evaluation E).lift := by
  cases a <;> rfl

/-- A formula evaluation is one of the weakened evaluation, on the same set. -/
def formulaWeaken {C' : PacketCore Tag F n b} {T : PacketTest F n b O}
    {E : PacketEvaluation C' T} {f : Blueprint.PacketFormula C'} {D : Set ℂ}
    (V : FormulaEvaluation E f D) : FormulaEvaluation (E.weaken h) f D where
  atom_domains := fun a ha => by
    rw [atom_domain_weaken h hB E a]
    exact V.atom_domains a ha
  jet := V.jet
  local_formula := fun z hz => by
    obtain ⟨W, v, hW, hzW, hreps, hreg, hjet⟩ := V.local_formula z hz
    refine ⟨W, v, hW, hzW, fun a ha => ?_, hreg, hjet⟩
    rw [atom_lift_weaken h E a]
    exact hreps a ha

theorem inWindow_weaken {T : PacketTest F n b O} {H₀ H₁ : RateThreshold m}
    (hready : ∀ u, H₁.Ready T.path u → H₀.Ready T.path u) {u : ℝ}
    (hu : (T.weaken h).InWindow H₁ u) : T.InWindow H₀ u :=
  ⟨(sub_le_sub_left h.2.2.2.2.2.2.2.2.2.2.1 _).trans hu.1, hready _ hu.2⟩

include h in
theorem requestedBackgroundLabel_refines {sign : Bool} {j : Fin m} {α : Space j.val} {l : Fin m}
    (hl : RequestedBackgroundLabel R sign j α l) : RequestedBackgroundLabel O sign j α l := by
  obtain ⟨u, hu, hrest⟩ := hl
  exact ⟨u, h.2.2.2.1 u hu, hrest⟩

include h in
theorem requestedBackgroundTransition_refines {l : Fin m} {sign : Bool} {j : Fin m}
    {α : Space j.val} {t : TransitionRequest m} (ht : RequestedBackgroundTransition R l sign j α t) :
    RequestedBackgroundTransition O l sign j α t := by
  obtain ⟨hm, v, hv, hrest⟩ := ht
  exact ⟨hm, v, h.2.2.2.1 v hv, hrest⟩

variable (htay : R.taylorOrder = O.taylorOrder) {ι : Type} {fam : ControlledPacketTests F b O ι}

include hB in
theorem family_geometry_weaken (i : ι) :
    ((fam.weaken h htay).test i).geometry = (fam.test i).geometry :=
  (fam.test i).weaken_geometry_of_backstep h hB

include hB in
theorem scale_weaken (i : ι) (sign : Bool) (j l : Fin m) (z : ℂ) :
    (((fam.weaken h htay).test i).geometry.determination sign j).scale l z =
      ((fam.test i).geometry.determination sign j).scale l z := by
  rw [family_geometry_weaken h hB htay]
  exact rfl

/-- A background transition of a family is one of the weakened family, at a stronger threshold
and a larger constant. -/
def backgroundTransitionWeaken {C' : PacketCore Tag F n b} {E : ∀ i, PacketEvaluation C' (fam.test i)}
    {l : Fin m} {sign : Bool} {j : Fin m} {M : ℝ} {H₀ H₁ : RateThreshold m} {K₀ K₁ : ℝ}
    (hReady : ∀ i u, H₁.Ready (fam.test i).path u → H₀.Ready (fam.test i).path u)
    (hK : K₀ ≤ K₁) (U : UniformBackgroundTransition fam E l sign j M H₀ K₀) :
    UniformBackgroundTransition (fam.weaken h htay) (fun i => (E i).weaken h) l sign j M H₁ K₁ where
  truncation := U.truncation
  cutoff_positive := U.cutoff_positive
  truncation_terms := U.truncation_terms
  evaluation := fun i => formulaWeaken h hB ((U.evaluation i).restrict
    (admittedRegion_weaken (T := fam.test i) h (hReady i) sign j .fringe))
  estimate := fun i word hw z hz => by
    have hb := U.estimate i word (h.2.2.1 hw) z
      (admittedRegion_weaken (T := fam.test i) h (hReady i) sign j .fringe hz)
    rw [family_geometry_weaken h hB htay]
    exact hb.trans (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le)
  zero_child := fun i hj word hw z hz =>
    U.zero_child i hj word (h.2.2.1 hw) z
      (admittedRegion_weaken (T := fam.test i) h (hReady i) sign j .fringe hz)

/-- A background label transition of a family is one of the weakened family. -/
def backgroundLabelTransitionWeaken {C' : PacketCore Tag F n b}
    {E : ∀ i, PacketEvaluation C' (fam.test i)} {l : Fin m} {sign : Bool} {j : Fin m}
    {α : Space j.val} {M : ℝ} {H₀ H₁ : RateThreshold m} {K₀ K₁ : ℝ}
    (hReady : ∀ i u, H₁.Ready (fam.test i).path u → H₀.Ready (fam.test i).path u)
    (hK : K₀ ≤ K₁) (U : UniformBackgroundLabelTransition fam E l sign j α M H₀ K₀) :
    UniformBackgroundLabelTransition (fam.weaken h htay) (fun i => (E i).weaken h)
      l sign j α M H₁ K₁ where
  truncation := U.truncation
  truncation_terms := U.truncation_terms
  evaluation := fun i => formulaWeaken h hB ((U.evaluation i).restrict
    (admittedRegion_weaken (T := fam.test i) h (hReady i) sign j .fringe))
  estimate := fun i word hw z hz => by
    have hb := U.estimate i word (h.2.2.1 hw) z
      (admittedRegion_weaken (T := fam.test i) h (hReady i) sign j .fringe hz)
    rw [family_geometry_weaken h hB htay]
    exact hb.trans (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le)

end Weaken

/-! ## Requested atoms other than raws -/

section Requested

variable {C₁ C₂ : PacketCore Tag F n b} {R O : PacketRequest m n k b} {sign : Bool} {j : Fin m}

theorem requested_background {sign' : Bool} {l l' : Fin m}
    (ha : RequestedSourceObject (C := C₁) R sign j (.background sign' l l')) :
    RequestedSourceObject (C := C₂) O sign j (.background sign' l l') := by
  rcases ha with ⟨_, he, _⟩ | ⟨l₀, he⟩ | ⟨_, _, he, _⟩
  · cases he
  · cases he
    exact Or.inr (Or.inl ⟨_, rfl⟩)
  · cases he

theorem requested_backgroundRaw (h : R.Refines O) {l : Fin m} {sign' : Bool} {α : PacketLabel m}
    (ha : RequestedSourceObject (C := C₁) R sign j (.backgroundRaw l sign' α)) :
    RequestedSourceObject (C := C₂) O sign j (.backgroundRaw l sign' α) := by
  rcases ha with ⟨_, he, _⟩ | ⟨_, he⟩ | ⟨l₀, α₀, he, hreq⟩
  · cases he
  · cases he
  · cases he
    exact Or.inr (Or.inr ⟨_, α₀, rfl, requestedBackgroundLabel_refines h hreq⟩)

theorem not_requested_logarithm {sign' : Bool} {l l' : Fin m}
    (ha : RequestedSourceObject (C := C₁) R sign j (.logarithm sign' l l')) : False := by
  rcases ha with ⟨_, he, _⟩ | ⟨_, he⟩ | ⟨_, _, he, _⟩ <;> cases he

theorem not_requested_cutoff {c : C₁.Cutoff}
    (ha : RequestedSourceObject (C := C₁) R sign j (.cutoff c)) : False := by
  rcases ha with ⟨_, he, _⟩ | ⟨_, he⟩ | ⟨_, _, he, _⟩ <;> cases he

end Requested

/-! ## The output on the weakened family -/

section Output

variable (H : RegularOperation A B) (rm : Room A H.domain) {R O : PacketRequest m n k b}
  (h : R.Refines O) (hB : R.backstep = O.backstep) (htay : R.taylorOrder = O.taylorOrder)
  {ι : Type} (fam : ControlledPacketTests F b O ι) (E : ∀ i, PacketEvaluation C (fam.test i))
  (Em : ∀ i e, PacketEvaluation (A.core e) (fam.test i)) (window : ι → RateThreshold m)
  (ready : ∀ i, ∀ᶠ u in atTop, (window i).Ready ((fam.weaken h htay).test i).path u)
  (covers : ∀ i sign α z, ((fam.weaken h htay).test i).InWindow (window i) z.re →
    ((fam.weaken h htay).test i).MainDemandAt R sign α z →
    z ∈ outputDomain H ((fam.weaken h htay).test i) ((E i).weaken h)
      (fun e => (Em i e).weaken h) sign α)

/-- The output evaluations on the weakened family, from the weakened frame and members. -/
abbrev outputEvaluation (i : ι) : PacketEvaluation (core H rm) ((fam.weaken h htay).test i) :=
  familyEvaluation H rm (fam.weaken h htay) (fun i => (E i).weaken h)
    (fun i e => (Em i e).weaken h) window ready covers i

local notation "Out" => outputEvaluation H rm h htay fam E Em window ready covers

variable (BE : DifferentiatedPacketBounds fam E) {Hout : RateThreshold m}
  (hready : ∀ i u, Hout.Ready (fam.test i).path u → BE.threshold.Ready (fam.test i).path u)
  {K : ℝ} (hK : BE.constant ≤ K)

include hready in
/-- Every requested use of the output is covered in the window of a threshold stronger than the
frame's and the output's windows. -/
theorem output_coverage
    (hwin : ∀ i u, Hout.Ready (fam.test i).path u → (window i).Ready (fam.test i).path u)
    (i : ι) (z : ℂ) (hz : ((fam.weaken h htay).test i).InWindow Hout z.re) :
    ((fam.weaken h htay).test i).CoverAt (Out i).domain (Out i).backgroundRawDomain z := by
  refine ⟨fun sign α hd => covers i sign α z ⟨hz.1, hwin i _ hz.2⟩ hd, ?_⟩
  intro v hv l hl ho hzv
  exact (BE.coverage i z (inWindow_weaken (T := fam.test i) h (hready i) hz)).2 v (h.2.2.2.1 v hv)
    l hl ho ((fam.test i).ownerRegion_weaken_subset h _ _ _ hzv)

theorem growth_numerics {a K x y : ℝ} (hK : a ≤ K) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    a * x + a * y ≤ K * x + K * y :=
  add_le_add (mul_le_mul_of_nonneg_right hK hx) (mul_le_mul_of_nonneg_right hK hy)

include hB hready hK in
theorem output_background_raw_growth (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val) (l : Fin m)
    (hl : RequestedBackgroundLabel R sign j α l) (word : List (ComplexDerivativeSlot (n + k)))
    (hw : word ∈ R.derivatives) (z : ℂ)
    (hz : z ∈ (((fam.weaken h htay).test i).geometry.room sign j).belowSide)
    (hwin : ((fam.weaken h htay).test i).InWindow Hout z.re)
    (hd : ((fam.weaken h htay).test i).BackgroundDemandAt R l sign ⟨j.castSucc, α⟩ z) :
    logPlusNorm (((Out i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) ≤
      K * ((((fam.weaken h htay).test i).geometry.determination sign j).scale j z).re +
        K * ((fam.weaken h htay).test i).path.enteringExceptional j := by
  rw [family_geometry_weaken h hB htay] at hz ⊢
  have hb := BE.background_raw_growth i sign j α l (requestedBackgroundLabel_refines h hl) word
    (h.2.2.1 hw) z hz (inWindow_weaken (T := fam.test i) h (hready i) hwin)
    (backgroundDemandAt_weaken (T := fam.test i) h hd)
  have hs := (fam.test i).geometry.scale_re_positive (le_refl j)
    (((fam.test i).geometry.room sign j).belowSide_subset_domain hz)
  have he := (fam.test i).path.enteringExceptional_nonnegative j
  exact hb.trans (growth_numerics hK hs.le he)

include hB hready hK in
theorem output_background_raw_side (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val) (l : Fin m)
    (hl : RequestedBackgroundLabel R sign j α l) (word : List (ComplexDerivativeSlot (n + k)))
    (hw : word ∈ R.derivatives) (z : ℂ)
    (hz : z ∈ (((fam.weaken h htay).test i).geometry.room sign j).fringe)
    (hwin : ((fam.weaken h htay).test i).InWindow Hout z.re)
    (hd : ((fam.weaken h htay).test i).BackgroundDemandAt R l sign ⟨j.castSucc, α⟩ z) :
    logPlusNorm (((Out i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) ≤
      K * ((((fam.weaken h htay).test i).geometry.determination sign j).scale j z).re := by
  rw [family_geometry_weaken h hB htay] at hz ⊢
  have hb := BE.background_raw_side i sign j α l (requestedBackgroundLabel_refines h hl) word
    (h.2.2.1 hw) z hz (inWindow_weaken (T := fam.test i) h (hready i) hwin)
    (backgroundDemandAt_weaken (T := fam.test i) h hd)
  have hs := (fam.test i).geometry.scale_re_positive (le_refl j)
    (((fam.test i).geometry.room sign j).belowSide_subset_domain
      (((fam.test i).geometry.room sign j).fringe_subset_belowSide hz))
  exact hb.trans (mul_le_mul_of_nonneg_right hK hs.le)

include hB hready in
theorem output_background_jets :
    ∃ K' : ℝ, ∀ i sign (j : Fin m) l, ∀ word ∈ R.derivatives, ∀ z,
      z ∈ (((fam.weaken h htay).test i).geometry.room sign j).belowSide →
      Hout.Ready ((fam.weaken h htay).test i).path z.re →
        ‖((Out i).background sign j l).jet word z‖ ≤ K' := by
  obtain ⟨K', hK'⟩ := BE.background_jets
  refine ⟨K', fun i sign j l word hw z hz hr => ?_⟩
  rw [family_geometry_weaken h hB htay] at hz
  exact hK' i sign j l word (h.2.2.1 hw) z hz (hready i _ hr)

include hB hready hK in
theorem output_background_join (i : ι) (sign : Bool) (j : Fin m) (hj : j.val + 1 < m) (l : Fin m)
    (z : ℂ) (hz : z ∈ (((fam.weaken h htay).test i).geometry.room sign j).collar)
    (hr : Hout.Ready ((fam.weaken h htay).test i).path z.re) :
    ‖((Out i).background sign j l).jet [] z - ((Out i).background sign ⟨j.val + 1, hj⟩ l).jet [] z‖ ≤
      K * Real.exp (-BE.joinPrecision * ((fam.weaken h htay).test i).path.joinCost j z.re) := by
  rw [family_geometry_weaken h hB htay] at hz
  exact (BE.background_join i sign j hj l z hz (hready i _ hr)).trans
    (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le)

include hB hready hK in
theorem output_background_fringe (i : ι) (sign : Bool) (j : Fin m) (hj : j.val + 1 < m) (l : Fin m)
    (z : ℂ) (hz : z ∈ (((fam.weaken h htay).test i).geometry.room sign j).fringe)
    (hr : Hout.Ready ((fam.weaken h htay).test i).path z.re) :
    ‖((Out i).background sign j l).jet [] z - ((Out i).background sign ⟨j.val + 1, hj⟩ l).jet [] z‖ ≤
      K * Real.exp (-BE.fringePrecision *
        ((((fam.weaken h htay).test i).geometry.determination sign j).scale j z).re) := by
  rw [family_geometry_weaken h hB htay] at hz
  rw [scale_weaken h hB htay]
  exact (BE.background_fringe i sign j hj l z hz (hready i _ hr)).trans
    (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le)

include hB hready hK in
theorem output_differentiated_background_join (i : ι) (sign : Bool) (j : Fin m)
    (hj : j.val + 1 < m) (l : Fin m) (word : List (ComplexDerivativeSlot (n + k)))
    (hw : word ∈ R.derivatives) (z : ℂ)
    (hz : z ∈ (((fam.weaken h htay).test i).geometry.room sign j).collar)
    (hr : Hout.Ready ((fam.weaken h htay).test i).path z.re) :
    ‖((Out i).background sign j l).jet word z -
        ((Out i).background sign ⟨j.val + 1, hj⟩ l).jet word z‖ ≤
      K * Real.exp (-BE.joinPrecision * ((fam.weaken h htay).test i).path.joinCost j z.re) := by
  rw [family_geometry_weaken h hB htay] at hz
  exact (BE.differentiated_background_join i sign j hj l word (h.2.2.1 hw) z hz (hready i _ hr)).trans
    (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le)

/-- The zero-prefix background transitions of the output are the frame's. -/
def outputBackgroundTransition (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
    (ht : t ∈ R.transitions) (hm : t.Matches sign j 0) :
    UniformBackgroundTransition (fam.weaken h htay) (Out) l sign j t.budget Hout K :=
  frameBackgroundTransition H rm (fam.weaken h htay) (fun i => (E i).weaken h)
    (fun i e => (Em i e).weaken h) window ready covers (fun _ _ hu => hu) le_rfl
    (backgroundTransitionWeaken h hB htay hready hK
      (BE.background_transition l sign j t (h.2.2.2.2.2.2.1 t ht) hm))

/-- The background transitions of the output at nonzero prefixes are the frame's. -/
def outputBackgroundLabelTransition (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hα : α ≠ 0)
    (hreq : RequestedBackgroundTransition R l sign j α t) :
    UniformBackgroundLabelTransition (fam.weaken h htay) (Out) l sign j α t.budget Hout K :=
  frameBackgroundLabelTransition H rm (fam.weaken h htay) (fun i => (E i).weaken h)
    (fun i e => (Em i e).weaken h) window ready covers (fun _ _ hu => hu) le_rfl
    (backgroundLabelTransitionWeaken h hB htay hready hK
      (BE.background_label_transition l sign j α t (h.2.2.2.2.2.2.1 t ht) hα
        (requestedBackgroundTransition_refines h hreq)))

/-- The source decompositions of the requested atoms of the output other than raws are the
frame's, weakened. -/
def frameSources (i : ι) (sign : Bool) (j : Fin m) :
    ∀ a : PacketAtom (core H rm), RequestedSourceObject R sign j a → ¬ IsRaw a →
      ∀ word ∈ R.derivatives, ∀ dir, SourceDecomposition (Out i) sign j a word dir Hout
  | .background sign' l l', ha, _, word, hw, dir =>
    frameDecomposition H rm ((fam.weaken h htay).test i) ((E i).weaken h)
      (fun e => (Em i e).weaken h) (window i) (ready i) (covers i) (fun _ hu => hu)
      (a := .background sign' l l') (fun hr => hr)
      (decompositionWeaken h hB (E i) (hready i)
        (BE.sources i sign j (.background sign' l l') (requested_background ha) word
          (h.2.2.1 hw) dir))
  | .backgroundRaw l sign' α, ha, _, word, hw, dir =>
    frameDecomposition H rm ((fam.weaken h htay).test i) ((E i).weaken h)
      (fun e => (Em i e).weaken h) (window i) (ready i) (covers i) (fun _ hu => hu)
      (a := .backgroundRaw l sign' α) (fun hr => hr)
      (decompositionWeaken h hB (E i) (hready i)
        (BE.sources i sign j (.backgroundRaw l sign' α) (requested_backgroundRaw h ha) word
          (h.2.2.1 hw) dir))
  | .raw _ _, _, hraw, _, _, _ => (hraw trivial).elim
  | .logarithm _ _ _, ha, _, _, _, _ => (not_requested_logarithm ha).elim
  | .cutoff _, ha, _, _, _, _ => (not_requested_cutoff ha).elim

theorem frameSources_count (i : ι) (sign : Bool) (j : Fin m) (a : PacketAtom (core H rm))
    (ha : RequestedSourceObject R sign j a) (hraw : ¬ IsRaw a)
    (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ R.derivatives)
    (dir : DefectDirection (n + k)) :
    (frameSources H rm h hB htay fam E Em window ready covers BE hready i sign j a ha hraw word hw
      dir).count ≤ BE.sourceCount := by
  cases a with
  | background sign' l l' =>
    exact BE.source_count i sign j _ (requested_background ha) word (h.2.2.1 hw) dir
  | backgroundRaw l sign' α =>
    exact BE.source_count i sign j _ (requested_backgroundRaw h ha) word (h.2.2.1 hw) dir
  | raw _ _ => exact (hraw trivial).elim
  | logarithm _ _ _ => exact (not_requested_logarithm ha).elim
  | cutoff _ => exact (not_requested_cutoff ha).elim

theorem frameSources_precision (i : ι) (sign : Bool) (j : Fin m) (a : PacketAtom (core H rm))
    (ha : RequestedSourceObject R sign j a) (hraw : ¬ IsRaw a)
    (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ R.derivatives)
    (dir : DefectDirection (n + k))
    (q : Fin (frameSources H rm h hB htay fam E Em window ready covers BE hready i sign j a ha hraw
      word hw dir).count) :
    BE.sourcePrecision ≤ ((frameSources H rm h hB htay fam E Em window ready covers BE hready i sign
      j a ha hraw word hw dir).source q).precision := by
  cases a with
  | background sign' l l' =>
    exact BE.source_precision i sign j _ (requested_background ha) word (h.2.2.1 hw) dir q
  | backgroundRaw l sign' α =>
    exact BE.source_precision i sign j _ (requested_backgroundRaw h ha) word (h.2.2.1 hw) dir q
  | raw _ _ => exact (hraw trivial).elim
  | logarithm _ _ _ => exact (not_requested_logarithm ha).elim
  | cutoff _ => exact (not_requested_cutoff ha).elim

theorem frameSources_costLower (i : ι) (sign : Bool) (j : Fin m) (a : PacketAtom (core H rm))
    (ha : RequestedSourceObject R sign j a) (hraw : ¬ IsRaw a)
    (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ R.derivatives)
    (dir : DefectDirection (n + k))
    (q : Fin (frameSources H rm h hB htay fam E Em window ready covers BE hready i sign j a ha hraw
      word hw dir).count) :
    BE.sourcePrecision ≤ ((frameSources H rm h hB htay fam E Em window ready covers BE hready i sign
      j a ha hraw word hw dir).source q).costLower := by
  cases a with
  | background sign' l l' =>
    exact BE.source_cost_lower i sign j _ (requested_background ha) word (h.2.2.1 hw) dir q
  | backgroundRaw l sign' α =>
    exact BE.source_cost_lower i sign j _ (requested_backgroundRaw h ha) word (h.2.2.1 hw) dir q
  | raw _ _ => exact (hraw trivial).elim
  | logarithm _ _ _ => exact (not_requested_logarithm ha).elim
  | cutoff _ => exact (not_requested_cutoff ha).elim

include hK in
theorem frameSources_prefactor (i : ι) (sign : Bool) (j : Fin m) (a : PacketAtom (core H rm))
    (ha : RequestedSourceObject R sign j a) (hraw : ¬ IsRaw a)
    (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ R.derivatives)
    (dir : DefectDirection (n + k))
    (q : Fin (frameSources H rm h hB htay fam E Em window ready covers BE hready i sign j a ha hraw
      word hw dir).count) :
    ((frameSources H rm h hB htay fam E Em window ready covers BE hready i sign j a ha hraw word hw
      dir).source q).prefactor ≤ K := by
  cases a with
  | background sign' l l' =>
    exact (BE.source_prefactor i sign j _ (requested_background ha) word (h.2.2.1 hw) dir q).trans hK
  | backgroundRaw l sign' α =>
    exact (BE.source_prefactor i sign j _ (requested_backgroundRaw h ha) word (h.2.2.1 hw) dir
      q).trans hK
  | raw _ _ => exact (hraw trivial).elim
  | logarithm _ _ _ => exact (not_requested_logarithm ha).elim
  | cutoff _ => exact (not_requested_cutoff ha).elim

end Output

#print axioms formulaWeaken
#print axioms backgroundTransitionWeaken
#print axioms output_coverage
#print axioms output_background_raw_growth
#print axioms output_background_raw_side
#print axioms output_background_jets
#print axioms output_background_fringe
#print axioms output_differentiated_background_join
#print axioms outputBackgroundTransition
#print axioms outputBackgroundLabelTransition
#print axioms frameSources_count
#print axioms frameSources_prefactor

end Hilbert16.CleanRoom.PositiveAnalytic
