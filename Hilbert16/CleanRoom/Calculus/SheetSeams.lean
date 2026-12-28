import Mathlib.Data.Set.Finite.List
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.LimitingComplexJacobian
import Hilbert16.CleanRoom.Calculus.LocalImplicitJets
import Hilbert16.CleanRoom.Calculus.OldComparisonJacobian
import Hilbert16.CleanRoom.Calculus.OrdinaryCoefficientFreeJet
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.SheetPoints
import Hilbert16.CleanRoom.Calculus.TerminalJacobianColumns
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ImplicitRoots.ComplexJets
import Hilbert16.ImplicitRoots.Frames
import Hilbert16.Retest.FormalArray
/-! # Seams between sheets

On an own collar the equations of a band and those of the next one, or the limiting equations after the last band,
have nearly equal derivatives at one point. The two roots over the same independent input are then nearly equal with
all their derivatives, because the equations are regular on a ball of the unknown which contains both roots.
Source: `04-calculus.tex:210–220,889–925,971–996`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.ImplicitRoots Hilbert16.LocalElimination
open Hilbert16.ExponentialMonomial Hilbert16.TerminalModels
open scoped Topology

open private realUnknownJacobian_strict from Hilbert16.CleanRoom.Calculus.OldComparisonJacobian
open private ordinaryExtension_jet_translate from Hilbert16.CleanRoom.Calculus.OrdinaryCoefficientFreeJet

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u}

variable (P) in
/-- The limiting equations on the old inputs. -/
def limitField (Y : ComplexSpace ((n + q) + k)) : ComplexSpace q := fun c =>
  ordinaryCoefficientExtension ((P.equation c).coefficient true 0).value Y

variable (P) in
/-- Near the germ the limiting equations have bounded derivatives and the strict margin, for all free inputs.
Source: `04-calculus.tex:210–220,569–586,889–906`. -/
theorem limitField_near (N : ℕ) :
    ∃ ρ M : ℝ, 0 < ρ ∧ 0 ≤ M ∧ ∀ Y : ComplexSpace ((n + q) + k),
      (ordinaryProjectionCLM (n + q) k) Y ∈ ball (complexify (Fin.append b u)) ρ →
      ContDiffAt ℝ (⊤ : ℕ∞) (limitField P) Y ∧
      (∀ word : List (ComplexDerivativeSlot ((n + q) + k)), word.length ≤ N → ‖complexVectorJet word (limitField P) Y‖ ≤ M) ∧
      ‖ContinuousLinearMap.id ℝ (ComplexSpace q) -
        ((limitingComplexJacobian (squareRealLinearization P)).restrictScalars ℝ).symm.toContinuousLinearMap.comp
          ((fderiv ℝ (limitField P) Y).comp (unknownInclusion n k q))‖ < 1 / 2 := by
  classical
  let J := (limitingComplexJacobian (squareRealLinearization P)).restrictScalars ℝ
  obtain ⟨ε, ε0, strict⟩ := realUnknownJacobian_strict J
  obtain ⟨r, r0, columns⟩ := terminalUnknownColumns_near P ε0
  let base := complexify (Fin.append b u)
  let π : ComplexSpace ((n + q) + k) →L[ℝ] ComplexSpace (n + q) := (ordinaryProjectionCLM (n + q) k).restrictScalars ℝ
  let V : Set (ComplexSpace ((n + q) + k)) := π ⁻¹' ball base r
  have openV : IsOpen V := isOpen_ball.preimage π.continuous
  have smooth (Y : ComplexSpace ((n + q) + k)) (hY : Y ∈ V) : ContDiffAt ℝ (⊤ : ℕ∞) (limitField P) Y := by
    refine contDiffAt_pi.mpr fun c => ?_
    have inside := mem_iInter.mp ((columns true).1 hY) c
    have outer : ContDiffAt ℝ (⊤ : ℕ∞) ((P.equation c).coefficient true 0).value (π Y) :=
      (((P.equation c).coefficient true 0).analytic _ inside).contDiffAt.restrict_scalars ℝ
    exact outer.comp Y π.contDiff.contDiffAt
  have on : ContDiffOn ℝ (N : ℕ) (limitField P) V := fun Y hY =>
    ((smooth Y hY).of_le (by exact_mod_cast le_top)).contDiffWithinAt
  let Y₀ : ComplexSpace ((n + q) + k) := Fin.append base 0
  have project (v : ComplexSpace (n + q)) : π (Fin.append v 0) = v := by
    funext i
    change Fin.append v (0 : ComplexSpace k) (Fin.castAdd k i) = v i
    rw [Fin.append_left]
  have hit₀ : Y₀ ∈ V := by
    change π (Fin.append base 0) ∈ ball base r
    rw [project]
    exact mem_ball_self r0
  have finite := List.finite_length_le (ComplexDerivativeSlot ((n + q) + k)) N
  let M : ℝ := ∑ word ∈ finite.toFinset, (‖complexVectorJet word (limitField P) Y₀‖ + 1)
  have M0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => by positivity
  have bounded : ∀ᶠ Y in 𝓝 Y₀, ∀ word ∈ {word : List (ComplexDerivativeSlot ((n + q) + k)) | word.length ≤ N},
      ‖complexVectorJet word (limitField P) Y‖ ≤ M := by
    refine (eventually_all_finite finite).mpr fun word short => ?_
    have low : (word.map (complexFrame ((n + q) + k)).vec).length ≤ N := by simpa using short
    have jet : ContinuousAt (fun Y => ‖complexVectorJet word (limitField P) Y‖) Y₀ := by
      have h := (on.contDiffAt (openV.mem_nhds hit₀)).continuousAt_iteratedFDeriv
        (k := (word.map (complexFrame ((n + q) + k)).vec).length) (by exact_mod_cast low)
      have h' := ((ContinuousMultilinearMap.apply ℝ
        (fun _ : Fin (word.map (complexFrame ((n + q) + k)).vec).length => ComplexSpace ((n + q) + k)) (ComplexSpace q)
          (fun i => (word.map (complexFrame ((n + q) + k)).vec).get i)).continuous.continuousAt.comp h).norm
      refine h'.congr ?_
      filter_upwards [openV.mem_nhds hit₀] with Y hY
      rw [complexVectorJet_eq_iteratedFDeriv openV on word short hY]
      rfl
    refine (jet.eventually (gt_mem_nhds (lt_add_one _))).mono fun Y h => h.le.trans ?_
    exact Finset.single_le_sum (f := fun word => ‖complexVectorJet word (limitField P) Y₀‖ + 1) (fun _ _ => by positivity)
      (finite.mem_toFinset.mpr short)
  obtain ⟨δ, δ0, inside⟩ := Metric.eventually_nhds_iff_ball.mp bounded
  refine ⟨min r δ, M, lt_min r0 δ0, M0, fun Y hY => ⟨smooth Y (ball_subset_ball (min_le_left _ _) hY), fun word short => ?_, ?_⟩⟩
  · let Y' : ComplexSpace ((n + q) + k) := Fin.append (π Y) 0
    have near : Y' ∈ ball Y₀ δ := by
      refine mem_ball_iff_norm.mpr ((pi_norm_lt_iff δ0).mpr fun i => ?_)
      refine Fin.addCases (fun l => ?_) (fun l => ?_) i
      · simp only [Pi.sub_apply, Y', Y₀, Fin.append_left]
        exact (norm_le_pi_norm (π Y - base) l).trans_lt
          (mem_ball_iff_norm.mp (ball_subset_ball (min_le_right _ _) hY))
      · simp only [Pi.sub_apply, Y', Y₀, Fin.append_right, sub_self, norm_zero]
        exact δ0
    have h := inside Y' near word short
    have same : complexVectorJet word (limitField P) Y = complexVectorJet word (limitField P) Y' := by
      funext c
      have move := ordinaryExtension_jet_translate ((P.equation c).coefficient true 0).value word (Y - Y') (fun i => by
        simp only [Pi.sub_apply, Y', Fin.append_left]
        exact sub_self _) Y'
      rw [add_sub_cancel] at move
      exact move
    rw [same]
    exact h
  · have hitV : Y ∈ V := ball_subset_ball (min_le_left _ _) hY
    let D := (fderiv ℝ (limitField P) Y).comp (unknownInclusion n k q)
    have column (j : Fin q) (imaginary : Bool) :
        ‖(J.toContinuousLinearMap - D) (Pi.single j (if imaginary then Complex.I else 1))‖ ≤ ε := by
      refine (pi_norm_le_iff_of_nonneg ε0.le).mpr fun c => ?_
      have direction : unknownInclusion n k q (Pi.single j (if imaginary then Complex.I else 1)) =
          Pi.single (Fin.castAdd k (Fin.natAdd n j)) (if imaginary then Complex.I else 1) := by
        rw [unknownInclusion_apply]
        funext i
        refine Fin.addCases (fun l => ?_) (fun l => ?_) i
        · refine Fin.addCases (fun l => ?_) (fun l => ?_) l
          · have ne : Fin.castAdd k (Fin.castAdd q l) ≠ Fin.castAdd k (Fin.natAdd n j) := fun h => by
              have := congrArg Fin.val h
              simp only [Fin.val_castAdd, Fin.val_natAdd] at this
              have := l.isLt
              omega
            simp only [ordinaryGraphInput, Fin.append_left, Pi.zero_apply]
            rw [Pi.single_eq_of_ne ne]
          · by_cases same : l = j
            · subst same
              simp only [ordinaryGraphInput, Fin.append_left, Fin.append_right, Pi.single_eq_same]
            · have ne : Fin.castAdd k (Fin.natAdd n l) ≠ Fin.castAdd k (Fin.natAdd n j) := fun h => same (by
                have := congrArg Fin.val h
                simp only [Fin.val_castAdd, Fin.val_natAdd] at this
                exact Fin.ext (by omega))
              simp only [ordinaryGraphInput, Fin.append_left, Fin.append_right]
              rw [Pi.single_eq_of_ne same, Pi.single_eq_of_ne ne]
        · have ne : Fin.natAdd (n + q) l ≠ Fin.castAdd k (Fin.natAdd n j) := fun h => by
            have := congrArg Fin.val h
            simp only [Fin.val_castAdd, Fin.val_natAdd] at this
            have := j.isLt
            omega
          simp only [ordinaryGraphInput, Fin.append_right, Pi.zero_apply]
          rw [Pi.single_eq_of_ne ne]
      have component : D (Pi.single j (if imaginary then Complex.I else 1)) c =
          complexIndependentJet [(Fin.castAdd k (Fin.natAdd n j), imaginary)]
            (ordinaryCoefficientExtension ((P.equation c).coefficient true 0).value) Y := by
        have whole := (smooth Y hitV).differentiableAt (by simp)
        have h := hasFDerivAt_pi'.mp whole.hasFDerivAt c
        change (fderiv ℝ (limitField P) Y) (unknownInclusion n k q _) c = _
        rw [direction]
        change _ = fderiv ℝ (ordinaryCoefficientExtension ((P.equation c).coefficient true 0).value) Y _
        exact (congrArg (fun L : ComplexSpace ((n + q) + k) →L[ℝ] ℂ =>
          L (Pi.single (Fin.castAdd k (Fin.natAdd n j)) (if imaginary then Complex.I else 1))) h.fderiv).symm
      change ‖J (Pi.single j (if imaginary then Complex.I else 1)) c - D (Pi.single j (if imaginary then Complex.I else 1)) c‖ ≤ ε
      rw [component]
      exact (columns true).2 Y hitV c j imaginary
    exact strict D (fun j => column j false) (fun j => column j true)

variable (P) in
/-- Near the germ the limiting equations have the strict margin and, for every order, bounded derivatives, in one
neighbourhood for all orders and all free inputs: the equations read the ordinary coordinates only, and their jets are
bounded on a compact ball of these coordinates. Source: `04-calculus.tex:210–220,569–586,889–906`. -/
theorem limitField_near_uniform :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ N : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ Y : ComplexSpace ((n + q) + k),
      (ordinaryProjectionCLM (n + q) k) Y ∈ ball (complexify (Fin.append b u)) ρ →
      ContDiffAt ℝ (⊤ : ℕ∞) (limitField P) Y ∧
      (∀ word : List (ComplexDerivativeSlot ((n + q) + k)), word.length ≤ N → ‖complexVectorJet word (limitField P) Y‖ ≤ M) ∧
      ‖ContinuousLinearMap.id ℝ (ComplexSpace q) -
        ((limitingComplexJacobian (squareRealLinearization P)).restrictScalars ℝ).symm.toContinuousLinearMap.comp
          ((fderiv ℝ (limitField P) Y).comp (unknownInclusion n k q))‖ < 1 / 2 := by
  classical
  let J := (limitingComplexJacobian (squareRealLinearization P)).restrictScalars ℝ
  obtain ⟨ε, ε0, strict⟩ := realUnknownJacobian_strict J
  obtain ⟨r, r0, columns⟩ := terminalUnknownColumns_near P ε0
  let base := complexify (Fin.append b u)
  let π : ComplexSpace ((n + q) + k) →L[ℝ] ComplexSpace (n + q) := (ordinaryProjectionCLM (n + q) k).restrictScalars ℝ
  let V : Set (ComplexSpace ((n + q) + k)) := π ⁻¹' ball base r
  have openV : IsOpen V := isOpen_ball.preimage π.continuous
  have smooth (Y : ComplexSpace ((n + q) + k)) (hY : Y ∈ V) : ContDiffAt ℝ (⊤ : ℕ∞) (limitField P) Y := by
    refine contDiffAt_pi.mpr fun c => ?_
    have inside := mem_iInter.mp ((columns true).1 hY) c
    have outer : ContDiffAt ℝ (⊤ : ℕ∞) ((P.equation c).coefficient true 0).value (π Y) :=
      (((P.equation c).coefficient true 0).analytic _ inside).contDiffAt.restrict_scalars ℝ
    exact outer.comp Y π.contDiff.contDiffAt
  have project (v : ComplexSpace (n + q)) : π (Fin.append v 0) = v := by
    funext i
    change Fin.append v (0 : ComplexSpace k) (Fin.castAdd k i) = v i
    rw [Fin.append_left]
  refine ⟨r / 2, half_pos r0, fun N => ?_⟩
  have on : ContDiffOn ℝ (N : ℕ) (limitField P) V := fun Y hY =>
    ((smooth Y hY).of_le (by exact_mod_cast le_top)).contDiffWithinAt
  let K : Set (ComplexSpace ((n + q) + k)) := (fun v => Fin.append v (0 : ComplexSpace k)) '' closedBall base (r / 2)
  have compactK : IsCompact K := (isCompact_closedBall base (r / 2)).image
    (continuous_pi fun i => Fin.addCases (fun j => by simpa only [Fin.append_left] using continuous_apply j)
      (fun j => by simpa only [Fin.append_right] using continuous_const) i)
  have KV : K ⊆ V := by
    rintro _ ⟨v, hv, rfl⟩
    change π (Fin.append v 0) ∈ ball base r
    rw [project]
    exact closedBall_subset_ball (half_lt_self r0) hv
  have finite := List.finite_length_le (ComplexDerivativeSlot ((n + q) + k)) N
  have jetCont (word : List (ComplexDerivativeSlot ((n + q) + k))) (short : word.length ≤ N) :
      ContinuousOn (fun Y => ‖complexVectorJet word (limitField P) Y‖) V := by
    intro Y₁ hY₁
    have low : (word.map (complexFrame ((n + q) + k)).vec).length ≤ N := by simpa using short
    have h := (on.contDiffAt (openV.mem_nhds hY₁)).continuousAt_iteratedFDeriv
      (k := (word.map (complexFrame ((n + q) + k)).vec).length) (by exact_mod_cast low)
    have h' := ((ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin (word.map (complexFrame ((n + q) + k)).vec).length => ComplexSpace ((n + q) + k)) (ComplexSpace q)
        (fun i => (word.map (complexFrame ((n + q) + k)).vec).get i)).continuous.continuousAt.comp h).norm
    refine (h'.congr ?_).continuousWithinAt
    filter_upwards [openV.mem_nhds hY₁] with Y hY
    rw [complexVectorJet_eq_iteratedFDeriv openV on word short hY]
    rfl
  let total : ComplexSpace ((n + q) + k) → ℝ := fun Y =>
    ∑ word ∈ finite.toFinset, ‖complexVectorJet word (limitField P) Y‖
  have totalCont : ContinuousOn total V :=
    continuousOn_finset_sum _ fun word hw => jetCont word (finite.mem_toFinset.mp hw)
  obtain ⟨M, hM⟩ := compactK.exists_bound_of_continuousOn (totalCont.mono KV)
  refine ⟨max M 0, le_max_right _ _, fun Y hY => ⟨smooth Y (ball_subset_ball (half_le_self r0.le) hY),
    fun word short => ?_, ?_⟩⟩
  · let Y' : ComplexSpace ((n + q) + k) := Fin.append (π Y) 0
    have inK : Y' ∈ K := ⟨π Y, ball_subset_closedBall hY, rfl⟩
    have same : complexVectorJet word (limitField P) Y = complexVectorJet word (limitField P) Y' := by
      funext c
      have move := ordinaryExtension_jet_translate ((P.equation c).coefficient true 0).value word (Y - Y') (fun i => by
        simp only [Pi.sub_apply, Y', Fin.append_left]
        exact sub_self _) Y'
      rw [add_sub_cancel] at move
      exact move
    rw [same]
    have term : ‖complexVectorJet word (limitField P) Y'‖ ≤ total Y' :=
      Finset.single_le_sum (f := fun word => ‖complexVectorJet word (limitField P) Y'‖) (fun _ _ => norm_nonneg _)
        (finite.mem_toFinset.mpr short)
    have bounded := hM Y' inK
    rw [Real.norm_eq_abs] at bounded
    exact term.trans ((le_abs_self _).trans (bounded.trans (le_max_left _ _)))
  · have hitV : Y ∈ V := ball_subset_ball (half_le_self r0.le) hY
    let D := (fderiv ℝ (limitField P) Y).comp (unknownInclusion n k q)
    have column (j : Fin q) (imaginary : Bool) :
        ‖(J.toContinuousLinearMap - D) (Pi.single j (if imaginary then Complex.I else 1))‖ ≤ ε := by
      refine (pi_norm_le_iff_of_nonneg ε0.le).mpr fun c => ?_
      have direction : unknownInclusion n k q (Pi.single j (if imaginary then Complex.I else 1)) =
          Pi.single (Fin.castAdd k (Fin.natAdd n j)) (if imaginary then Complex.I else 1) := by
        rw [unknownInclusion_apply]
        funext i
        refine Fin.addCases (fun l => ?_) (fun l => ?_) i
        · refine Fin.addCases (fun l => ?_) (fun l => ?_) l
          · have ne : Fin.castAdd k (Fin.castAdd q l) ≠ Fin.castAdd k (Fin.natAdd n j) := fun h => by
              have := congrArg Fin.val h
              simp only [Fin.val_castAdd, Fin.val_natAdd] at this
              have := l.isLt
              omega
            simp only [ordinaryGraphInput, Fin.append_left, Pi.zero_apply]
            rw [Pi.single_eq_of_ne ne]
          · by_cases same : l = j
            · subst same
              simp only [ordinaryGraphInput, Fin.append_left, Fin.append_right, Pi.single_eq_same]
            · have ne : Fin.castAdd k (Fin.natAdd n l) ≠ Fin.castAdd k (Fin.natAdd n j) := fun h => same (by
                have := congrArg Fin.val h
                simp only [Fin.val_castAdd, Fin.val_natAdd] at this
                exact Fin.ext (by omega))
              simp only [ordinaryGraphInput, Fin.append_left, Fin.append_right]
              rw [Pi.single_eq_of_ne same, Pi.single_eq_of_ne ne]
        · have ne : Fin.natAdd (n + q) l ≠ Fin.castAdd k (Fin.natAdd n j) := fun h => by
            have := congrArg Fin.val h
            simp only [Fin.val_castAdd, Fin.val_natAdd] at this
            have := j.isLt
            omega
          simp only [ordinaryGraphInput, Fin.append_right, Pi.zero_apply]
          rw [Pi.single_eq_of_ne ne]
      have component : D (Pi.single j (if imaginary then Complex.I else 1)) c =
          complexIndependentJet [(Fin.castAdd k (Fin.natAdd n j), imaginary)]
            (ordinaryCoefficientExtension ((P.equation c).coefficient true 0).value) Y := by
        have whole := (smooth Y hitV).differentiableAt (by simp)
        have h := hasFDerivAt_pi'.mp whole.hasFDerivAt c
        change (fderiv ℝ (limitField P) Y) (unknownInclusion n k q _) c = _
        rw [direction]
        change _ = fderiv ℝ (ordinaryCoefficientExtension ((P.equation c).coefficient true 0).value) Y _
        exact (congrArg (fun L : ComplexSpace ((n + q) + k) →L[ℝ] ℂ =>
          L (Pi.single (Fin.castAdd k (Fin.natAdd n j)) (if imaginary then Complex.I else 1))) h.fderiv).symm
      change ‖J (Pi.single j (if imaginary then Complex.I else 1)) c - D (Pi.single j (if imaginary then Complex.I else 1)) c‖ ≤ ε
      rw [component]
      exact (columns true).2 Y hitV c j imaginary
    exact strict D (fun j => column j false) (fun j => column j true)


/-- The seams of the raws are seams of the equations of the bands.
Source: `04-calculus.tex:494–605,971–996`. -/
theorem CoreSquare.fieldSeam (S : CoreSquare P) {N : ℕ} {Q : PacketRequest m (n + q) k (Fin.append b u)}
    (words : ∀ word : List (ComplexDerivativeSlot ((n + q) + k)), word.length ≤ N → word ∈ Q.derivatives)
    {error : ℝ} (error0 : 0 ≤ error) {lift : Bool → Fin m → Tag} {sign : Bool} {j : Fin m} {Y : ComplexSpace ((n + q) + k)}
    (seams : ∀ c, ∃ ρ : RepresentativeAt ((S.core c).raw sign ⟨j.castSucc, 0⟩) (lift sign j) Y,
      BandSeam (S.core c) Q error lift ρ) :
    (∀ h : j.val + 1 < m, ∀ word : List (ComplexDerivativeSlot ((n + q) + k)), word.length ≤ N →
      ‖complexVectorJet word (bandField P sign j (lift sign j)) Y -
        complexVectorJet word (bandField P sign ⟨j.val + 1, h⟩ (lift sign ⟨j.val + 1, h⟩)) Y‖ ≤ error) ∧
    (j.val + 1 = m → ∀ word : List (ComplexDerivativeSlot ((n + q) + k)), word.length ≤ N →
      ‖complexVectorJet word (bandField P sign j (lift sign j)) Y - complexVectorJet word (limitField P) Y‖ ≤ error) := by
  choose ρ seam using seams
  have jet {j' : Fin m} (c : Fin q) (ρ' : RepresentativeAt ((S.core c).raw sign ⟨j'.castSucc, 0⟩) (lift sign j') Y)
      (word : List (ComplexDerivativeSlot ((n + q) + k))) : complexVectorJet word (bandField P sign j' (lift sign j')) Y c =
        complexIndependentJet word (((S.core c).raw sign ⟨j'.castSucc, 0⟩).value ρ'.representative) Y :=
    (jet_congr_germ (S.bandField_germ ρ') word).eq_of_nhds
  refine ⟨fun h word short => ?_, fun last word short => ?_⟩
  · refine (pi_norm_le_iff_of_nonneg error0).mpr fun c => ?_
    obtain ⟨ρ', close⟩ := (seam c).next h
    rw [Pi.sub_apply, jet c (ρ c), jet c ρ']
    exact close word (words word short)
  · refine (pi_norm_le_iff_of_nonneg error0).mpr fun c => ?_
    rw [Pi.sub_apply, jet c (ρ c)]
    have same : ((P.equation c).coefficient true 0).value = ((S.core c).coefficient true 0).value := by
      have : ∀ {A A' : PacketAtlas Tag F (n + q) (Fin.append b u)}, A = A' →
          (A'.coefficient true 0).value = (A.coefficient true 0).value := by rintro A _ rfl; rfl
      exact this (S.atlas c)
    change ‖_ - complexIndependentJet word (ordinaryCoefficientExtension ((P.equation c).coefficient true 0).value) Y‖ ≤ error
    rw [same]
    exact (seam c).last last word (words word short)

variable (P) in
/-- Two sheets over one input whose equations have nearly equal derivatives at the first root are nearly equal with
all their derivatives. Source: `04-calculus.tex:889–925,971–996`. -/
theorem exists_sheetSeam {N : ℕ} (N1 : 1 ≤ N) {M : ℝ} (M0 : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {sign : Bool} {j j' : Fin m} {y : ComplexSpace (n + k)} (sheet : TestedSheet P sign j y)
      (sheet' : TestedSheet P sign j' y) {weight ε : ℝ} {logs : Fin k → ℝ} {centre : ComplexSpace q} {ρ : ℝ},
      SquareRead P sign j sheet.lift N M weight ε logs (ordinaryGraphInput y (sheet.graph y)) →
      (∀ x ∈ closedBall centre ρ, SquareRead P sign j' sheet'.lift (N + 1) M weight ε logs (ordinaryGraphInput y x)) →
      sheet.graph y ∈ closedBall centre ρ → sheet'.graph y ∈ closedBall centre ρ → ∀ error : ℝ, 0 ≤ error →
      (∀ word : List (ComplexDerivativeSlot ((n + q) + k)), word.length ≤ N →
        ‖complexVectorJet word (bandField P sign j sheet.lift) (ordinaryGraphInput y (sheet.graph y)) -
          complexVectorJet word (bandField P sign j' sheet'.lift) (ordinaryGraphInput y (sheet.graph y))‖ ≤ error) →
      ∀ word : List (ComplexDerivativeSlot (n + k)), word.length ≤ N →
        ‖complexVectorJet word sheet.graph y - complexVectorJet word sheet'.graph y‖ ≤ C * error := by
  let J := (limitingComplexJacobian (squareRealLinearization P)).restrictScalars ℝ
  obtain ⟨C, C0, seam⟩ := exists_fieldSeam (n + k) q ((n + q) + k) N N1 M0 (norm_nonneg J.symm.toContinuousLinearMap)
  refine ⟨C, C0, fun {sign j j' y} sheet sheet' {weight ε logs centre ρ} read reads in₁ in₂ error error0 close => ?_⟩
  refine seam _ _ _ _ _ _ y J (closedBall centre ρ) (read.pointEquation le_rfl)
    ((reads _ in₂).pointEquation (Nat.le_succ N)) le_rfl (convex_closedBall _ _) in₁ in₂ (fun x hx => ?_) error error0
    (fun word short => by rw [inclusions_add]; exact close word short)
  rw [inclusions_add]
  exact ⟨(reads x hx).smooth.of_le (by exact_mod_cast le_top), fun word _ short => (reads x hx).jets word short, (reads x hx).margin.le⟩

variable (P) in
/-- A sheet whose equations are near the limiting ones at its root is near the limiting root, with all its
derivatives. Source: `04-calculus.tex:210–220,923–925,971–996`. -/
theorem exists_limitSeam {N : ℕ} (N1 : 1 ≤ N) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ M : ℝ, 0 ≤ M → ∃ C : ℝ, 0 < C ∧ ∀ {sign : Bool} {j : Fin m} {y : ComplexSpace (n + k)} (sheet : TestedSheet P sign j y)
      {weight ε : ℝ} {logs : Fin k → ℝ} (v : ComplexSpace (n + k) → ComplexSpace q),
      SquareRead P sign j sheet.lift N M weight ε logs (ordinaryGraphInput y (sheet.graph y)) →
      ContDiffAt ℝ (⊤ : ℕ∞) v y → (∀ᶠ w in 𝓝 y, limitField P (ordinaryGraphInput w (v w)) = 0) →
      (ordinaryProjectionCLM (n + q) k) (ordinaryGraphInput y (sheet.graph y)) ∈ ball (complexify (Fin.append b u)) ρ →
      (ordinaryProjectionCLM (n + q) k) (ordinaryGraphInput y (v y)) ∈ ball (complexify (Fin.append b u)) ρ →
      ∀ error : ℝ, 0 ≤ error →
      (∀ word : List (ComplexDerivativeSlot ((n + q) + k)), word.length ≤ N →
        ‖complexVectorJet word (bandField P sign j sheet.lift) (ordinaryGraphInput y (sheet.graph y)) -
          complexVectorJet word (limitField P) (ordinaryGraphInput y (sheet.graph y))‖ ≤ error) →
      ∀ word : List (ComplexDerivativeSlot (n + k)), word.length ≤ N →
        ‖complexVectorJet word sheet.graph y - complexVectorJet word v y‖ ≤ C * error := by
  let J := (limitingComplexJacobian (squareRealLinearization P)).restrictScalars ℝ
  obtain ⟨ρ, M', ρ0, M'0, near⟩ := limitField_near P (N + 1)
  refine ⟨ρ, ρ0, fun M M0 => ?_⟩
  obtain ⟨C, C0, seam⟩ := exists_fieldSeam (n + k) q ((n + q) + k) N N1 (M := max M M') (M0.trans (le_max_left _ _))
    (norm_nonneg J.symm.toContinuousLinearMap)
  refine ⟨C, C0, fun {sign j y} sheet {weight ε logs} v read smooth zero in₁ in₂ error error0 close => ?_⟩
  have first := read.pointEquation le_rfl
  have second : PointEquation (sourceInclusion n k q) (unknownInclusion n k q) (limitField P) v y N (max M M')
      ‖J.symm.toContinuousLinearMap‖ := by
    obtain ⟨whole, jets, margin⟩ := near _ in₂
    refine ⟨sourceInclusion_norm, unknownInclusion_norm, ?_, smooth.of_le (by exact_mod_cast le_top), ?_, ⟨J, le_rfl, ?_⟩,
      fun word _ short => ?_⟩
    · rw [inclusions_add]; exact whole.of_le (by exact_mod_cast le_top)
    · filter_upwards [zero] with w hw
      rw [inclusions_add]
      exact hw
    · rw [inclusions_add]; exact margin
    · rw [inclusions_add]; exact (jets word (short.trans (Nat.le_succ N))).trans (le_max_right _ _)
  let S : Set (ComplexSpace q) := {x | (ordinaryProjectionCLM (n + q) k) (ordinaryGraphInput y x) ∈ ball (complexify (Fin.append b u)) ρ}
  have convexS : Convex ℝ S := by
    intro x hx x' hx' s t hs ht sum
    have h := convex_ball (complexify (Fin.append b u)) ρ hx hx' hs ht sum
    have same : (ordinaryProjectionCLM (n + q) k) (ordinaryGraphInput y (s • x + t • x')) =
        s • (ordinaryProjectionCLM (n + q) k) (ordinaryGraphInput y x) +
          t • (ordinaryProjectionCLM (n + q) k) (ordinaryGraphInput y x') := by
      have split (v : ComplexSpace (n + k)) : v = s • v + t • v := by rw [← add_smul, sum, one_smul]
      let π : ComplexSpace ((n + q) + k) →L[ℝ] ComplexSpace (n + q) := (ordinaryProjectionCLM (n + q) k).restrictScalars ℝ
      change π _ = s • π _ + t • π _
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      rw [← inclusions_add, ← inclusions_add, ← inclusions_add, map_add, map_smul, map_smul]
      conv_lhs => rw [split y, map_add, map_smul, map_smul]
      rw [smul_add, smul_add]
      abel
    change (ordinaryProjectionCLM (n + q) k) (ordinaryGraphInput y (s • x + t • x')) ∈ ball (complexify (Fin.append b u)) ρ
    rw [same]
    exact h
  refine seam _ _ _ _ _ _ y J S { first with jets := fun word pos short => (first.jets word pos short).trans (le_max_left _ _) }
    second le_rfl convexS in₁ in₂ (fun x hx => ?_) error error0 (fun word short => by rw [inclusions_add]; exact close word short)
  obtain ⟨whole, jets, margin⟩ := near _ hx
  rw [inclusions_add]
  exact ⟨whole.of_le (by exact_mod_cast le_top), fun word _ short => (jets word short).trans (le_max_right _ _), margin.le⟩

variable (P) in
/-- One neighbourhood of the germ for every order: a sheet whose equations are near the limiting ones at its root is
near the limiting root, with all its derivatives. Source: `04-calculus.tex:210–220,923–925,971–996`. -/
theorem exists_limitSeam_uniform :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ N : ℕ, 1 ≤ N → ∀ M : ℝ, 0 ≤ M → ∃ C : ℝ, 0 < C ∧ ∀ {sign : Bool} {j : Fin m} {y : ComplexSpace (n + k)} (sheet : TestedSheet P sign j y)
      {weight ε : ℝ} {logs : Fin k → ℝ} (v : ComplexSpace (n + k) → ComplexSpace q),
      SquareRead P sign j sheet.lift N M weight ε logs (ordinaryGraphInput y (sheet.graph y)) →
      ContDiffAt ℝ (⊤ : ℕ∞) v y → (∀ᶠ w in 𝓝 y, limitField P (ordinaryGraphInput w (v w)) = 0) →
      (ordinaryProjectionCLM (n + q) k) (ordinaryGraphInput y (sheet.graph y)) ∈ ball (complexify (Fin.append b u)) ρ →
      (ordinaryProjectionCLM (n + q) k) (ordinaryGraphInput y (v y)) ∈ ball (complexify (Fin.append b u)) ρ →
      ∀ error : ℝ, 0 ≤ error →
      (∀ word : List (ComplexDerivativeSlot ((n + q) + k)), word.length ≤ N →
        ‖complexVectorJet word (bandField P sign j sheet.lift) (ordinaryGraphInput y (sheet.graph y)) -
          complexVectorJet word (limitField P) (ordinaryGraphInput y (sheet.graph y))‖ ≤ error) →
      ∀ word : List (ComplexDerivativeSlot (n + k)), word.length ≤ N →
        ‖complexVectorJet word sheet.graph y - complexVectorJet word v y‖ ≤ C * error := by
  let J := (limitingComplexJacobian (squareRealLinearization P)).restrictScalars ℝ
  obtain ⟨ρ, ρ0, uniform⟩ := limitField_near_uniform P
  refine ⟨ρ, ρ0, fun N N1 M M0 => ?_⟩
  obtain ⟨M', M'0, near⟩ := uniform (N + 1)
  obtain ⟨C, C0, seam⟩ := exists_fieldSeam (n + k) q ((n + q) + k) N N1 (M := max M M') (M0.trans (le_max_left _ _))
    (norm_nonneg J.symm.toContinuousLinearMap)
  refine ⟨C, C0, fun {sign j y} sheet {weight ε logs} v read smooth zero in₁ in₂ error error0 close => ?_⟩
  have first := read.pointEquation le_rfl
  have second : PointEquation (sourceInclusion n k q) (unknownInclusion n k q) (limitField P) v y N (max M M')
      ‖J.symm.toContinuousLinearMap‖ := by
    obtain ⟨whole, jets, margin⟩ := near _ in₂
    refine ⟨sourceInclusion_norm, unknownInclusion_norm, ?_, smooth.of_le (by exact_mod_cast le_top), ?_, ⟨J, le_rfl, ?_⟩,
      fun word _ short => ?_⟩
    · rw [inclusions_add]; exact whole.of_le (by exact_mod_cast le_top)
    · filter_upwards [zero] with w hw
      rw [inclusions_add]
      exact hw
    · rw [inclusions_add]; exact margin
    · rw [inclusions_add]; exact (jets word (short.trans (Nat.le_succ N))).trans (le_max_right _ _)
  let S : Set (ComplexSpace q) := {x | (ordinaryProjectionCLM (n + q) k) (ordinaryGraphInput y x) ∈ ball (complexify (Fin.append b u)) ρ}
  have convexS : Convex ℝ S := by
    intro x hx x' hx' s t hs ht sum
    have h := convex_ball (complexify (Fin.append b u)) ρ hx hx' hs ht sum
    have same : (ordinaryProjectionCLM (n + q) k) (ordinaryGraphInput y (s • x + t • x')) =
        s • (ordinaryProjectionCLM (n + q) k) (ordinaryGraphInput y x) +
          t • (ordinaryProjectionCLM (n + q) k) (ordinaryGraphInput y x') := by
      have split (v : ComplexSpace (n + k)) : v = s • v + t • v := by rw [← add_smul, sum, one_smul]
      let π : ComplexSpace ((n + q) + k) →L[ℝ] ComplexSpace (n + q) := (ordinaryProjectionCLM (n + q) k).restrictScalars ℝ
      change π _ = s • π _ + t • π _
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      rw [← inclusions_add, ← inclusions_add, ← inclusions_add, map_add, map_smul, map_smul]
      conv_lhs => rw [split y, map_add, map_smul, map_smul]
      rw [smul_add, smul_add]
      abel
    change (ordinaryProjectionCLM (n + q) k) (ordinaryGraphInput y (s • x + t • x')) ∈ ball (complexify (Fin.append b u)) ρ
    rw [same]
    exact h
  refine seam _ _ _ _ _ _ y J S { first with jets := fun word pos short => (first.jets word pos short).trans (le_max_left _ _) }
    second le_rfl convexS in₁ in₂ (fun x hx => ?_) error error0 (fun word short => by rw [inclusions_add]; exact close word short)
  obtain ⟨whole, jets, margin⟩ := near _ hx
  rw [inclusions_add]
  exact ⟨whole.of_le (by exact_mod_cast le_top), fun word _ short => (jets word short).trans (le_max_right _ _), margin.le⟩

#print axioms limitField_near
#print axioms limitField_near_uniform
#print axioms CoreSquare.fieldSeam
#print axioms exists_sheetSeam
#print axioms exists_limitSeam
#print axioms exists_limitSeam_uniform

end Hilbert16.CleanRoom
