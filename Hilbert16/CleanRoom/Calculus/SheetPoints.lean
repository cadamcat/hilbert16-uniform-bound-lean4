import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.DiscardedFreeJets
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.GraphCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.ColumnResidual
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FiberTube
import Hilbert16.CleanRoom.Calculus.LimitingComplexJacobian
import Hilbert16.CleanRoom.Calculus.LocalImplicitJets
import Hilbert16.CleanRoom.Calculus.OldTubeEquation
import Hilbert16.CleanRoom.Calculus.OrdinaryCoefficientFreeJet
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.RecordedSheets
import Hilbert16.CleanRoom.FirstFreeSlot
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ImplicitRoots.ComplexJets
import Hilbert16.ImplicitRoots.Frames
import Hilbert16.Retest.FormalArray
/-! # The derivatives of a sheet at one point

The equations of a band are read at one determination near a point of a sheet: their derivatives are bounded, those
in the free directions are small in the scale of any free direction which they contain, and the unknown derivatives
have the strict margin. The derivatives of the sheet then have the same bounds.
Source: `04-calculus.tex:101–109,588–605,839–869,889–961`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.ImplicitRoots Hilbert16.LocalElimination
open Hilbert16.ExponentialMonomial Hilbert16.TerminalModels
open scoped Topology

theorem jet_congr_germ {d : ℕ} {f g : ComplexSpace d → ℂ} {x : ComplexSpace d} (h : f =ᶠ[𝓝 x] g)
    (word : List (ComplexDerivativeSlot d)) : complexIndependentJet word f =ᶠ[𝓝 x] complexIndependentJet word g := by
  induction word with
  | nil => exact h
  | cons slot word ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with y hy
    simp only [complexIndependentJet, hy]

section Inclusions

variable (n k q : ℕ)

/-- The independent inputs in the inputs of the old equations. -/
def sourceInclusion : ComplexSpace (n + k) →L[ℝ] ComplexSpace ((n + q) + k) :=
  ((ordinaryGraphEquiv n k q).toContinuousLinearMap.restrictScalars ℝ).comp (ContinuousLinearMap.inl ℝ _ _)

/-- The unknown state in the inputs of the old equations. -/
def unknownInclusion : ComplexSpace q →L[ℝ] ComplexSpace ((n + q) + k) :=
  ((ordinaryGraphEquiv n k q).toContinuousLinearMap.restrictScalars ℝ).comp (ContinuousLinearMap.inr ℝ _ _)

variable {n k q}

theorem inclusions_add (y : ComplexSpace (n + k)) (x : ComplexSpace q) :
    sourceInclusion n k q y + unknownInclusion n k q x = ordinaryGraphInput y x := by
  change ordinaryGraphEquiv n k q (y, 0) + ordinaryGraphEquiv n k q (0, x) = _
  rw [← map_add]
  simp

theorem sourceInclusion_apply (y : ComplexSpace (n + k)) : sourceInclusion n k q y = ordinaryGraphInput y 0 := rfl

theorem unknownInclusion_apply (x : ComplexSpace q) : unknownInclusion n k q x = ordinaryGraphInput 0 x := rfl

theorem sourceInclusion_norm : ‖sourceInclusion n k q‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  rw [one_mul, sourceInclusion_apply]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;> simp only [ordinaryGraphInput, Fin.append_left, Fin.append_right]
    · exact norm_le_pi_norm y _
    · simp
  · simp only [ordinaryGraphInput, Fin.append_right]
    exact norm_le_pi_norm y _

theorem unknownInclusion_norm : ‖unknownInclusion n k q‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  rw [one_mul, unknownInclusion_apply]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;> simp only [ordinaryGraphInput, Fin.append_left, Fin.append_right]
    · simp
    · exact norm_le_pi_norm y _
  · simp [ordinaryGraphInput]

/-- The slots of one free direction. -/
def freeSlots (d k : ℕ) (l : Fin k) : Set (ComplexDerivativeSlot (d + k)) := {s | s.1 = Fin.natAdd d l}

theorem sourceInclusion_free (l : Fin k) (e : ComplexSpace (n + k))
    (he : ∀ s ∉ freeSlots n k l, (complexFrame (n + k)).coord s e = 0) :
    ∀ s ∉ freeSlots (n + q) k l, (complexFrame ((n + q) + k)).coord s (sourceInclusion n k q e) = 0 := by
  have zero (i : Fin (n + k)) (h : i ≠ Fin.natAdd n l) : e i = 0 := by
    have re := he (i, false) (fun hs => h hs)
    have im := he (i, true) (fun hs => h hs)
    simp only [complexFrame_coord_apply, Bool.false_eq_true, if_false, if_true] at re im
    exact Complex.ext re im
  rintro ⟨i, imaginary⟩ hs
  have value : sourceInclusion n k q e i = 0 := by
    rw [sourceInclusion_apply]
    revert hs
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · intro _
      refine Fin.addCases (fun a => ?_) (fun a => ?_) a <;> simp only [ordinaryGraphInput, Fin.append_left, Fin.append_right]
      · refine zero _ fun h => ?_
        have := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        have := a.isLt
        omega
      · rfl
    · intro hs
      simp only [ordinaryGraphInput, Fin.append_right]
      refine zero _ fun h => hs ?_
      have := (Fin.natAdd_injective k n) h
      subst this
      exact rfl
  rw [complexFrame_coord_apply, value]
  simp

end Inclusions

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u}

variable (P) in
/-- The equations of a band at one determination, on the old inputs. -/
def bandField (sign : Bool) (j : Fin m) (tag : Tag) (Y : ComplexSpace ((n + q) + k)) : ComplexSpace q :=
  originalComparisonEquation P sign j tag (ordinaryGraphPair Y)

theorem bandField_input (sign : Bool) (j : Fin m) (tag : Tag) (y : ComplexSpace (n + k)) (x : ComplexSpace q) :
    bandField P sign j tag (ordinaryGraphInput y x) = originalComparisonEquation P sign j tag (y, x) := by
  rw [bandField, ordinaryGraphPair_input]

theorem CoreSquare.bandField_germ (S : CoreSquare P) {sign : Bool} {j : Fin m} {tag : Tag} {c : Fin q}
    {Y : ComplexSpace ((n + q) + k)} (r : RepresentativeAt ((S.core c).raw sign ⟨j.castSucc, 0⟩) tag Y) :
    (fun Y => bandField P sign j tag Y c) =ᶠ[𝓝 Y] ((S.core c).raw sign ⟨j.castSucc, 0⟩).value r.representative := by
  have place : stateInput (ordinaryGraphPair Y) = Y := ordinaryGraphInput_pair Y
  let r' : RepresentativeAt ((S.core c).raw sign ⟨j.castSucc, 0⟩) tag (stateInput (ordinaryGraphPair Y)) :=
    ⟨r.representative, by rw [place]; exact r.contains, r.same_lift⟩
  have continuous : ContinuousAt (ordinaryGraphPair (n := n) (k := k) (q := q)) Y :=
    (ordinaryGraphEquiv n k q).symm.continuous.continuousAt
  filter_upwards [continuous.eventually (S.comparison_germ r')] with Z hZ
  refine hZ.trans ?_
  exact congrArg _ (ordinaryGraphInput_pair Z)

variable (P) in
/-- The equations of a band are read near a point: bounded derivatives, small derivatives in free directions, and the
strict margin of the unknown derivatives.
Source: `04-calculus.tex:101–109,588–605,839–869`. -/
structure SquareRead (sign : Bool) (j : Fin m) (tag : Tag) (N : ℕ) (M weight ε : ℝ) (logs : Fin k → ℝ)
    (Y : ComplexSpace ((n + q) + k)) : Prop where
  represented : ∀ c, Nonempty (RepresentativeAt ((P.equation c).raw sign ⟨j.castSucc, 0⟩) tag Y)
  smooth : ContDiffAt ℝ (⊤ : ℕ∞) (bandField P sign j tag) Y
  jets : ∀ word : List (ComplexDerivativeSlot ((n + q) + k)), word.length ≤ N →
    ‖complexVectorJet word (bandField P sign j tag) Y‖ ≤ M
  free : ∀ word : List (ComplexDerivativeSlot ((n + q) + k)), word.length ≤ N → ∀ l : Fin k,
    (∃ slot ∈ word, slot ∈ freeSlots (n + q) k l) → j ≤ F.freeNode l →
      Real.exp (weight * logs l) * ‖complexVectorJet word (bandField P sign j tag) Y‖ ≤ ε
  early : ∀ word : List (ComplexDerivativeSlot ((n + q) + k)), word.length ≤ N → ∀ l : Fin k,
    (∃ slot ∈ word, slot ∈ freeSlots (n + q) k l) → F.freeNode l < j →
      complexVectorJet word (bandField P sign j tag) Y = 0
  margin : ‖ContinuousLinearMap.id ℝ (ComplexSpace q) -
    ((limitingComplexJacobian (squareRealLinearization P)).restrictScalars ℝ).symm.toContinuousLinearMap.comp
      ((fderiv ℝ (bandField P sign j tag) Y).comp (unknownInclusion n k q))‖ < 1 / 2

/-- The unknown derivatives of the equations on the old inputs. -/
theorem bandField_unknown {sign : Bool} {j : Fin m} {tag : Tag} {y : ComplexSpace (n + k)} {x : ComplexSpace q}
    (smooth : ContDiffAt ℝ (⊤ : ℕ∞) (bandField P sign j tag) (ordinaryGraphInput y x)) :
    (fderiv ℝ (bandField P sign j tag) (ordinaryGraphInput y x)).comp (unknownInclusion n k q) =
      fderiv ℝ (fun a => originalComparisonEquation P sign j tag (y, a)) x := by
  have inner : HasFDerivAt (fun a => sourceInclusion n k q y + unknownInclusion n k q a) (unknownInclusion n k q) x :=
    (unknownInclusion n k q).hasFDerivAt.const_add _
  have outer := (smooth.differentiableAt (by simp)).hasFDerivAt
  rw [← inclusions_add] at outer
  have total := outer.comp x inner
  have same : (bandField P sign j tag ∘ fun a => sourceInclusion n k q y + unknownInclusion n k q a) =
      fun a => originalComparisonEquation P sign j tag (y, a) := by
    funext a
    simp only [Function.comp_apply, inclusions_add, bandField_input]
  rw [same, inclusions_add] at total
  exact total.fderiv.symm

/-- The angular reads of the equations of a square at one point near the germ.
Source: `04-calculus.tex:101–109,494–605,839–869`. -/
theorem CoreSquare.squareRead (S : CoreSquare P) {N : ℕ} (N1 : 1 ≤ N) :
    ∃ r η : ℝ, 0 < r ∧ 0 < η ∧ ∀ {Q : PacketRequest m (n + q) k (Fin.append b u)},
      (∀ word : List (ComplexDerivativeSlot ((n + q) + k)), word.length ≤ N → word ∈ Q.derivatives) →
      ∀ {M weight ε : ℝ} {logs : Fin k → ℝ} {sign : Bool} {j : Fin m} {tag : Tag} {Y : ComplexSpace ((n + q) + k)},
        0 ≤ M → 0 ≤ weight → 0 ≤ ε → ε ≤ η → (∀ l, 0 ≤ logs l) → (∀ l l', F.freeNode l ≤ F.freeNode l' → logs l' ≤ logs l) →
        (ordinaryProjectionCLM (n + q) k) Y ∈ ball (complexify (Fin.append b u)) r →
        (∀ c, ∃ ρ : RepresentativeAt ((S.core c).raw sign ⟨j.castSucc, 0⟩) tag Y,
          BandRead (S.core c) Q M weight ε logs ρ) →
        SquareRead P sign j tag N (max M ε) weight ε logs Y := by
  obtain ⟨r, η, r0, η0, margin⟩ := squareMargin P
  refine ⟨r, η, r0, η0, ?_⟩
  intro Q words M weight ε logs sign j tag Y M0 weight0 ε0 small logs0 logOrder near reads
  choose ρ good using reads
  have germ (c : Fin q) := S.bandField_germ (ρ c)
  have jet (word : List (ComplexDerivativeSlot ((n + q) + k))) (c : Fin q) :
      complexVectorJet word (bandField P sign j tag) Y c =
        complexIndependentJet word (((S.core c).raw sign ⟨j.castSucc, 0⟩).value (ρ c).representative) Y :=
    (jet_congr_germ (germ c) word).eq_of_nhds
  -- the first free direction of a word
  have split (word : List (ComplexDerivativeSlot ((n + q) + k))) (short : word.length ≤ N) (c : Fin q) :
      (OrdinaryDerivativeWord word ∧
        ‖complexIndependentJet word (((S.core c).raw sign ⟨j.castSucc, 0⟩).value (ρ c).representative) Y‖ ≤ M) ∨
      ∃ l, EarliestFreeDerivative (F := F) word l ∧ (F.freeNode l < j →
          complexIndependentJet word (((S.core c).raw sign ⟨j.castSucc, 0⟩).value (ρ c).representative) Y = 0) ∧
        (j ≤ F.freeNode l → Real.exp (weight * logs l) *
          ‖complexIndependentJet word (((S.core c).raw sign ⟨j.castSucc, 0⟩).value (ρ c).representative) Y‖ ≤ ε) := by
    rcases Calculation.first_free_slot F word with only | ⟨l, first⟩
    · exact .inl ⟨only, (good c).ordinary word (words word short) only⟩
    · refine .inr ⟨l, first, fun early => ?_, fun kept => (good c).free word (words word short) l first kept⟩
      obtain ⟨imaginary, member⟩ := first.1
      exact Hilbert16.AnalyticOperations.complexIndependentJet_discarded_free ((S.core c).raw sign ⟨j.castSucc, 0⟩) _ _
        ((S.core c).raw_independent sign ⟨j.castSucc, 0⟩) (ρ c).representative word l imaginary member early (ρ c).contains
  have smooth : ContDiffAt ℝ (⊤ : ℕ∞) (bandField P sign j tag) Y := contDiffAt_pi.mpr fun c =>
    ((((S.core c).raw sign ⟨j.castSucc, 0⟩).smooth _).contDiffAt
      ((((S.core c).raw sign ⟨j.castSucc, 0⟩).domain_open _).mem_nhds (ρ c).contains)).congr_of_eventuallyEq (germ c)
  have largeN : 0 ≤ max M ε := M0.trans (le_max_left _ _)
  refine ⟨fun c => ?_, smooth, fun word short => ?_, fun word short l hit kept => ?_, fun word short l hit early => ?_, ?_⟩
  · have move : ∀ {A A' : PacketAtlas Tag F (n + q) (Fin.append b u)}, A = A' →
        RepresentativeAt (A.raw sign ⟨j.castSucc, 0⟩) tag Y → Nonempty (RepresentativeAt (A'.raw sign ⟨j.castSucc, 0⟩) tag Y) := by
      rintro A _ rfl r
      exact ⟨r⟩
    exact move (S.atlas c) (ρ c)
  · refine (pi_norm_le_iff_of_nonneg largeN).mpr fun c => ?_
    rw [jet]
    rcases split word short c with ⟨_, h⟩ | ⟨l, _, early, kept⟩
    · exact h.trans (le_max_left _ _)
    · rcases lt_or_ge (F.freeNode l) j with h | h
      · rw [early h, norm_zero]; exact largeN
      · refine le_trans ?_ ((kept h).trans (le_max_right _ _))
        exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg weight0 (logs0 l)))
  · rw [← le_div_iff₀' (Real.exp_pos _)]
    refine (pi_norm_le_iff_of_nonneg (div_nonneg ε0 (Real.exp_pos _).le)).mpr fun c => ?_
    rw [le_div_iff₀' (Real.exp_pos _), jet]
    obtain ⟨⟨i, imaginary⟩, member, at_⟩ := hit
    obtain rfl : i = Fin.natAdd (n + q) l := at_
    rcases split word short c with ⟨only, _⟩ | ⟨l', first, zero, kept'⟩
    · have := only _ member
      simp only [Fin.val_natAdd] at this
      omega
    · have before := first.2 l imaginary member
      rcases lt_or_ge (F.freeNode l') j with h | h
      · rw [zero h, norm_zero, mul_zero]; exact ε0
      · refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)) (kept' h)
        exact mul_le_mul_of_nonneg_left (logOrder _ _ before) weight0
  · funext c
    rw [jet]
    obtain ⟨⟨i, imaginary⟩, member, at_⟩ := hit
    obtain rfl : i = Fin.natAdd (n + q) l := at_
    exact Hilbert16.AnalyticOperations.complexIndependentJet_discarded_free ((S.core c).raw sign ⟨j.castSucc, 0⟩) _ _
      ((S.core c).raw_independent sign ⟨j.castSucc, 0⟩) (ρ c).representative word l imaginary member early (ρ c).contains
  · obtain ⟨y, x, rfl⟩ : ∃ y x, Y = ordinaryGraphInput y x :=
      ⟨(ordinaryGraphPair Y).1, (ordinaryGraphPair Y).2, (ordinaryGraphInput_pair Y).symm⟩
    rw [bandField_unknown smooth]
    have move : ∀ {A A' : PacketAtlas Tag F (n + q) (Fin.append b u)}, A = A' →
        (∃ ρ : RepresentativeAt (A.raw sign ⟨j.castSucc, 0⟩) tag (ordinaryGraphInput y x),
          ∀ (a : Fin q) (imaginary : Bool),
            ‖complexIndependentJet [(Fin.castAdd k (Fin.natAdd n a), imaginary)]
                ((A.raw sign ⟨j.castSucc, 0⟩).value ρ.representative) (ordinaryGraphInput y x) -
              complexIndependentJet [(Fin.castAdd k (Fin.natAdd n a), imaginary)]
                (ordinaryCoefficientExtension (A.coefficient true 0).value) (ordinaryGraphInput y x)‖ ≤ η) →
        ∃ ρ : RepresentativeAt (A'.raw sign ⟨j.castSucc, 0⟩) tag (ordinaryGraphInput y x),
          ∀ (a : Fin q) (imaginary : Bool),
            ‖complexIndependentJet [(Fin.castAdd k (Fin.natAdd n a), imaginary)]
                ((A'.raw sign ⟨j.castSucc, 0⟩).value ρ.representative) (ordinaryGraphInput y x) -
              complexIndependentJet [(Fin.castAdd k (Fin.natAdd n a), imaginary)]
                (ordinaryCoefficientExtension (A'.coefficient true 0).value) (ordinaryGraphInput y x)‖ ≤ η := by
      rintro A _ rfl h
      exact h
    have moved (c : Fin q) := move (S.atlas c) ⟨ρ c, fun a imaginary =>
      ((good c).close [(Fin.castAdd k (Fin.natAdd n a), imaginary)] (words _ (by simpa using N1)) (by
        intro slot hs
        rw [List.mem_singleton.mp hs]
        exact (Fin.natAdd n a).isLt)).trans small⟩
    choose ρ' paid using moved
    exact margin ρ' near paid

/-- The angular reads of the equations of a square at one point near the germ, with one radius for every order.
Source: `04-calculus.tex:101–109,494–605,839–869`. -/
theorem CoreSquare.squareRead_uniform (S : CoreSquare P) :
    ∃ r η : ℝ, 0 < r ∧ 0 < η ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ {Q : PacketRequest m (n + q) k (Fin.append b u)},
      (∀ word : List (ComplexDerivativeSlot ((n + q) + k)), word.length ≤ N → word ∈ Q.derivatives) →
      ∀ {M weight ε : ℝ} {logs : Fin k → ℝ} {sign : Bool} {j : Fin m} {tag : Tag} {Y : ComplexSpace ((n + q) + k)},
        0 ≤ M → 0 ≤ weight → 0 ≤ ε → ε ≤ η → (∀ l, 0 ≤ logs l) → (∀ l l', F.freeNode l ≤ F.freeNode l' → logs l' ≤ logs l) →
        (ordinaryProjectionCLM (n + q) k) Y ∈ ball (complexify (Fin.append b u)) r →
        (∀ c, ∃ ρ : RepresentativeAt ((S.core c).raw sign ⟨j.castSucc, 0⟩) tag Y,
          BandRead (S.core c) Q M weight ε logs ρ) →
        SquareRead P sign j tag N (max M ε) weight ε logs Y := by
  obtain ⟨r, η, r0, η0, margin⟩ := squareMargin P
  refine ⟨r, η, r0, η0, ?_⟩
  intro N N1 Q words M weight ε logs sign j tag Y M0 weight0 ε0 small logs0 logOrder near reads
  choose ρ good using reads
  have germ (c : Fin q) := S.bandField_germ (ρ c)
  have jet (word : List (ComplexDerivativeSlot ((n + q) + k))) (c : Fin q) :
      complexVectorJet word (bandField P sign j tag) Y c =
        complexIndependentJet word (((S.core c).raw sign ⟨j.castSucc, 0⟩).value (ρ c).representative) Y :=
    (jet_congr_germ (germ c) word).eq_of_nhds
  -- the first free direction of a word
  have split (word : List (ComplexDerivativeSlot ((n + q) + k))) (short : word.length ≤ N) (c : Fin q) :
      (OrdinaryDerivativeWord word ∧
        ‖complexIndependentJet word (((S.core c).raw sign ⟨j.castSucc, 0⟩).value (ρ c).representative) Y‖ ≤ M) ∨
      ∃ l, EarliestFreeDerivative (F := F) word l ∧ (F.freeNode l < j →
          complexIndependentJet word (((S.core c).raw sign ⟨j.castSucc, 0⟩).value (ρ c).representative) Y = 0) ∧
        (j ≤ F.freeNode l → Real.exp (weight * logs l) *
          ‖complexIndependentJet word (((S.core c).raw sign ⟨j.castSucc, 0⟩).value (ρ c).representative) Y‖ ≤ ε) := by
    rcases Calculation.first_free_slot F word with only | ⟨l, first⟩
    · exact .inl ⟨only, (good c).ordinary word (words word short) only⟩
    · refine .inr ⟨l, first, fun early => ?_, fun kept => (good c).free word (words word short) l first kept⟩
      obtain ⟨imaginary, member⟩ := first.1
      exact Hilbert16.AnalyticOperations.complexIndependentJet_discarded_free ((S.core c).raw sign ⟨j.castSucc, 0⟩) _ _
        ((S.core c).raw_independent sign ⟨j.castSucc, 0⟩) (ρ c).representative word l imaginary member early (ρ c).contains
  have smooth : ContDiffAt ℝ (⊤ : ℕ∞) (bandField P sign j tag) Y := contDiffAt_pi.mpr fun c =>
    ((((S.core c).raw sign ⟨j.castSucc, 0⟩).smooth _).contDiffAt
      ((((S.core c).raw sign ⟨j.castSucc, 0⟩).domain_open _).mem_nhds (ρ c).contains)).congr_of_eventuallyEq (germ c)
  have largeN : 0 ≤ max M ε := M0.trans (le_max_left _ _)
  refine ⟨fun c => ?_, smooth, fun word short => ?_, fun word short l hit kept => ?_, fun word short l hit early => ?_, ?_⟩
  · have move : ∀ {A A' : PacketAtlas Tag F (n + q) (Fin.append b u)}, A = A' →
        RepresentativeAt (A.raw sign ⟨j.castSucc, 0⟩) tag Y → Nonempty (RepresentativeAt (A'.raw sign ⟨j.castSucc, 0⟩) tag Y) := by
      rintro A _ rfl r
      exact ⟨r⟩
    exact move (S.atlas c) (ρ c)
  · refine (pi_norm_le_iff_of_nonneg largeN).mpr fun c => ?_
    rw [jet]
    rcases split word short c with ⟨_, h⟩ | ⟨l, _, early, kept⟩
    · exact h.trans (le_max_left _ _)
    · rcases lt_or_ge (F.freeNode l) j with h | h
      · rw [early h, norm_zero]; exact largeN
      · refine le_trans ?_ ((kept h).trans (le_max_right _ _))
        exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg weight0 (logs0 l)))
  · rw [← le_div_iff₀' (Real.exp_pos _)]
    refine (pi_norm_le_iff_of_nonneg (div_nonneg ε0 (Real.exp_pos _).le)).mpr fun c => ?_
    rw [le_div_iff₀' (Real.exp_pos _), jet]
    obtain ⟨⟨i, imaginary⟩, member, at_⟩ := hit
    obtain rfl : i = Fin.natAdd (n + q) l := at_
    rcases split word short c with ⟨only, _⟩ | ⟨l', first, zero, kept'⟩
    · have := only _ member
      simp only [Fin.val_natAdd] at this
      omega
    · have before := first.2 l imaginary member
      rcases lt_or_ge (F.freeNode l') j with h | h
      · rw [zero h, norm_zero, mul_zero]; exact ε0
      · refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)) (kept' h)
        exact mul_le_mul_of_nonneg_left (logOrder _ _ before) weight0
  · funext c
    rw [jet]
    obtain ⟨⟨i, imaginary⟩, member, at_⟩ := hit
    obtain rfl : i = Fin.natAdd (n + q) l := at_
    exact Hilbert16.AnalyticOperations.complexIndependentJet_discarded_free ((S.core c).raw sign ⟨j.castSucc, 0⟩) _ _
      ((S.core c).raw_independent sign ⟨j.castSucc, 0⟩) (ρ c).representative word l imaginary member early (ρ c).contains
  · obtain ⟨y, x, rfl⟩ : ∃ y x, Y = ordinaryGraphInput y x :=
      ⟨(ordinaryGraphPair Y).1, (ordinaryGraphPair Y).2, (ordinaryGraphInput_pair Y).symm⟩
    rw [bandField_unknown smooth]
    have move : ∀ {A A' : PacketAtlas Tag F (n + q) (Fin.append b u)}, A = A' →
        (∃ ρ : RepresentativeAt (A.raw sign ⟨j.castSucc, 0⟩) tag (ordinaryGraphInput y x),
          ∀ (a : Fin q) (imaginary : Bool),
            ‖complexIndependentJet [(Fin.castAdd k (Fin.natAdd n a), imaginary)]
                ((A.raw sign ⟨j.castSucc, 0⟩).value ρ.representative) (ordinaryGraphInput y x) -
              complexIndependentJet [(Fin.castAdd k (Fin.natAdd n a), imaginary)]
                (ordinaryCoefficientExtension (A.coefficient true 0).value) (ordinaryGraphInput y x)‖ ≤ η) →
        ∃ ρ : RepresentativeAt (A'.raw sign ⟨j.castSucc, 0⟩) tag (ordinaryGraphInput y x),
          ∀ (a : Fin q) (imaginary : Bool),
            ‖complexIndependentJet [(Fin.castAdd k (Fin.natAdd n a), imaginary)]
                ((A'.raw sign ⟨j.castSucc, 0⟩).value ρ.representative) (ordinaryGraphInput y x) -
              complexIndependentJet [(Fin.castAdd k (Fin.natAdd n a), imaginary)]
                (ordinaryCoefficientExtension (A'.coefficient true 0).value) (ordinaryGraphInput y x)‖ ≤ η := by
      rintro A _ rfl h
      exact h
    have moved (c : Fin q) := move (S.atlas c) ⟨ρ c, fun a imaginary =>
      ((good c).close [(Fin.castAdd k (Fin.natAdd n a), imaginary)] (words _ (by simpa using N1)) (by
        intro slot hs
        rw [List.mem_singleton.mp hs]
        exact (Fin.natAdd n a).isLt)).trans small⟩
    choose ρ' paid using moved
    exact margin ρ' near paid

/-- A sheet through a read point solves its equations there with the margin.
Source: `04-calculus.tex:825–869,889–925`. -/
theorem SquareRead.pointEquation {sign : Bool} {j : Fin m} {N r : ℕ} {M weight ε : ℝ} {logs : Fin k → ℝ}
    {y : ComplexSpace (n + k)} {sheet : TestedSheet P sign j y}
    (read : SquareRead P sign j sheet.lift N M weight ε logs (ordinaryGraphInput y (sheet.graph y))) (le : r ≤ N) :
    PointEquation (sourceInclusion n k q) (unknownInclusion n k q) (bandField P sign j sheet.lift) sheet.graph y r M
      ‖((limitingComplexJacobian (squareRealLinearization P)).restrictScalars ℝ).symm.toContinuousLinearMap‖ := by
  refine ⟨sourceInclusion_norm, unknownInclusion_norm, ?_, ?_, ?_, ⟨_, le_rfl, ?_⟩, fun word _ short => ?_⟩
  · rw [inclusions_add]
    exact read.smooth.of_le (by exact_mod_cast le_top)
  · exact (sheet.graph_smooth.contDiffAt (sheet.domain_open.mem_nhds sheet.contains)).of_le (by exact_mod_cast le_top)
  · filter_upwards [testedSheet_zero_near sheet] with w hw
    rw [inclusions_add, bandField_input]
    funext c
    obtain ⟨ρ, value⟩ := hw c
    rw [originalComparisonEquation_value c ρ, value]
    rfl
  · rw [inclusions_add]
    exact read.margin
  · rw [inclusions_add]
    exact read.jets word (short.trans le)

variable (P) in
/-- The derivatives of a sheet through a read point: they are bounded, small in the scale of any free direction which
they contain, and vanish in the discarded directions. Source: `04-calculus.tex:948–961`. -/
theorem exists_sheetJets {N : ℕ} (N1 : 1 ≤ N) {M : ℝ} (M0 : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {sign : Bool} {j : Fin m} {y : ComplexSpace (n + k)} (sheet : TestedSheet P sign j y)
      {weight ε : ℝ} {logs : Fin k → ℝ}, 0 < ε →
      SquareRead P sign j sheet.lift N M weight ε logs (ordinaryGraphInput y (sheet.graph y)) →
      (∀ word : List (ComplexDerivativeSlot (n + k)), 1 ≤ word.length → word.length ≤ N →
        ‖complexVectorJet word sheet.graph y‖ ≤ C) ∧
      (∀ word : List (ComplexDerivativeSlot (n + k)), word.length ≤ N → ∀ l : Fin k,
        (∃ slot ∈ word, slot ∈ freeSlots n k l) → j ≤ F.freeNode l →
          Real.exp (weight * logs l) * ‖complexVectorJet word sheet.graph y‖ ≤ C * ε) ∧
      ∀ word : List (ComplexDerivativeSlot (n + k)), word.length ≤ N → ∀ l : Fin k,
        (∃ slot ∈ word, slot ∈ freeSlots n k l) → F.freeNode l < j → complexVectorJet word sheet.graph y = 0 := by
  let K := ‖((limitingComplexJacobian (squareRealLinearization P)).restrictScalars ℝ).symm.toContinuousLinearMap‖
  obtain ⟨C, C0, bounds⟩ := exists_pointJets (n + k) q ((n + q) + k) N N1 M0 (norm_nonneg _ : 0 ≤ K)
  refine ⟨C, C0, fun {sign j y} sheet {weight ε logs} ε0 read => ?_⟩
  obtain ⟨_, plain, marked⟩ := bounds _ _ _ _ _ (read.pointEquation le_rfl)
  refine ⟨plain, fun word short l hit kept => ?_, fun word short l hit early => ?_⟩
  · have small := marked (freeSlots n k l) (freeSlots (n + q) k l) (ε / Real.exp (weight * logs l))
      (div_pos ε0 (Real.exp_pos _)) (sourceInclusion_free l) (fun word' _ short' hit' => by
        rw [inclusions_add, le_div_iff₀' (Real.exp_pos _)]
        exact read.free word' short' l hit' kept) word short hit
    rw [← mul_div_assoc, le_div_iff₀' (Real.exp_pos _)] at small
    exact small
  · have small (σ : ℝ) (σ0 : 0 < σ) : ‖complexVectorJet word sheet.graph y‖ ≤ C * σ :=
      marked (freeSlots n k l) (freeSlots (n + q) k l) σ σ0 (sourceInclusion_free l) (fun word' _ short' hit' => by
        rw [inclusions_add, read.early word' short' l hit' early, norm_zero]
        exact σ0.le) word short hit
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun δ δ0 => ?_)
    have := small (δ / C) (div_pos δ0 C0)
    rwa [mul_div_cancel₀ _ C0.ne', ← zero_add δ] at this

#print axioms exists_sheetJets
#print axioms CoreSquare.squareRead_uniform

end Hilbert16.CleanRoom
