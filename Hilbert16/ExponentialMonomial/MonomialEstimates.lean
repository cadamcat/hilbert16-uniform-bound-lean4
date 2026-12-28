import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.AffineSourceTransitions
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.PacketSourceCoverage
import Hilbert16.Blueprint.FlagCalculus.SourceDefects
import Hilbert16.Blueprint.FlagCalculus.SourceResponses
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.BackgroundOrdinary
import Hilbert16.ExponentialMonomial.BandProduct
import Hilbert16.ExponentialMonomial.DependentPower
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlan
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.ExponentialOrdinary
import Hilbert16.ExponentialMonomial.Pending.LeafProjectionFree
import Hilbert16.ExponentialMonomial.Pending.LeafProjectionMap
import Hilbert16.ExponentialMonomial.ProductOrdinary
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.RemainderJets
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.Shift
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.ScalarBudget2
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceFormula
import Hilbert16.PacketCalculus.AmbientJetProducts
import Hilbert16.PacketCalculus.AmbientRateTranslation
import Hilbert16.PacketCalculus.BandFormulaEvaluation
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.FormalExponential
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.LateralMonomial
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.LocalExponentSupport
import Hilbert16.PacketCalculus.LocalIncrementAlgebra
import Hilbert16.PacketCalculus.MonomialFormula
import Hilbert16.PacketCalculus.OrdinaryArithmetic
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.TriangularAnalytic
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.DerivativeSupport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# Raw jet identities for the displayed exponential monomial

Sub-lemmas of `monomialEstimates` (MonomialSkeleton.lean): the displayed
tail is depth-zero, so every proper nonterminal label is the constant-zero
raw function and every full-length label is an ordinary lift. Jets of those
raws are therefore the constant-zero jets and the ordinary-coefficient jets
composed with the ordinary projection. The root (current monomial) bounds
are the remaining analytic piece, handled separately.
Source: 04-calculus.tex:337–354.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Jets of a constant function vanish at every positive-length word. -/
theorem displayed_const_jet_zero {d : ℕ} (w : List (ComplexDerivativeSlot d))
    (z : ℂ) (x : ComplexSpace d) : w ≠ [] → complexIndependentJet w (fun _ => z) x = 0 := by
  revert x
  induction w with
  | nil => intro x hw; exact absurd rfl hw
  | cons slot rest ih =>
    intro x _
    by_cases hrr : rest = []
    · rw [hrr]
      show fderiv ℝ (Function.const _ z) x
        (Pi.single slot.1 (if slot.2 then Complex.I else 1)) = 0
      rw [fderiv_const]
      simp
    · have hfun : complexIndependentJet rest (fun _ => z) = fun _ => (0 : ℂ) :=
        funext fun y => ih y hrr
      show fderiv ℝ (complexIndependentJet rest (fun _ => z)) x _ = 0
      rw [hfun]
      simp

/-- Transport a representative value along a raw-function equality. -/
theorem raw_value_of_eq {Tag : Type} {d : ℕ} {g k : LiftedFunction Tag d}
    (h : g = k) (r : g.Representative) (x : ComplexSpace d) :
    g.value r x = k.value (cast (congrArg LiftedFunction.Representative h) r) x := by
  subst h
  rfl

/-- Full-length-label raw jets are ordinary-coefficient jets precomposed with
the ordinary projection. -/
theorem displayedLeafRaw_jet (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (sign : Bool) (α : PacketLabel m) (h : α.1.val = m) (h0 : α.1.val ≠ 0)
    (D : Set ℂ) (input : ℂ → ComplexSpace (n + k))
    (E : LiftedEvaluation (displayedRaw F C γ scaleCoeff scaleRep sign α) D input)
    (z : ℂ) (hz : z ∈ D) (word : List (ComplexDerivativeSlot (n + k))) :
    E.jet word z = complexIndependentJet word
      (fun x => (displayedCoeff F C γ scaleCoeff scaleRep sign (castLeaf α h)).value
        (ordinaryProjection x)) (input z) := by
  have hraw : displayedRaw F C γ scaleCoeff scaleRep sign α =
      ordinaryLifted Tag k
        (displayedCoeff F C γ scaleCoeff scaleRep sign (castLeaf α h)) :=
    displayedRaw_of_leaf F C γ scaleCoeff scaleRep sign α h h0
  obtain ⟨W, r, _, hzW, _, hlocal⟩ := E.locally_represented z hz
  have hjet := (hlocal z ⟨hzW, hz⟩).2 word
  have hfun : (displayedRaw F C γ scaleCoeff scaleRep sign α).value r =
      fun x => (displayedCoeff F C γ scaleCoeff scaleRep sign
        (castLeaf α h)).value (ordinaryProjection x) := by
    funext y
    have h1 := raw_value_of_eq hraw r y
    exact h1.trans rfl
  rw [hfun] at hjet
  exact hjet

/-- Full-length-label empty jets are ordinary-coefficient values at the
projected input point. -/
theorem displayedLeafRaw_jet_empty (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (sign : Bool) (α : PacketLabel m) (h : α.1.val = m) (h0 : α.1.val ≠ 0)
    (D : Set ℂ) (input : ℂ → ComplexSpace (n + k))
    (E : LiftedEvaluation (displayedRaw F C γ scaleCoeff scaleRep sign α) D input)
    (z : ℂ) (hz : z ∈ D) :
    E.jet [] z = (displayedCoeff F C γ scaleCoeff scaleRep sign
      (castLeaf α h)).value (ordinaryProjection (input z)) := by
  have hjet := displayedLeafRaw_jet F C γ scaleCoeff scaleRep sign α h h0
    D input E z hz []
  exact hjet

/-- Full-length-label raw jets along all-ordinary words factor through the
ordinary projection (`leafProjection_jet`). -/
theorem displayedLeafRaw_jet_ordinary (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (sign : Bool) (α : PacketLabel m) (h : α.1.val = m) (h0 : α.1.val ≠ 0)
    (D : Set ℂ) (input : ℂ → ComplexSpace (n + k))
    (E : LiftedEvaluation (displayedRaw F C γ scaleCoeff scaleRep sign α) D input)
    (z : ℂ) (hz : z ∈ D) (word : List (ComplexDerivativeSlot (n + k)))
    (w' : List (ComplexDerivativeSlot n))
    (hw' : word.map ordinarySlotOpt = w'.map some) :
    E.jet word z = complexIndependentJet w'
      (displayedCoeff F C γ scaleCoeff scaleRep sign (castLeaf α h)).value
      (ordinaryProjection (input z)) := by
  rw [displayedLeafRaw_jet F C γ scaleCoeff scaleRep sign α h h0 D input E z hz word]
  exact leafProjection_jet word _ (input z) w' hw'

/-- Full-length-label raw jets vanish whenever the derivative word contains a
free-direction slot (`leafProjection_jet_free`). -/
theorem displayedLeafRaw_jet_free (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (sign : Bool) (α : PacketLabel m) (h : α.1.val = m) (h0 : α.1.val ≠ 0)
    (D : Set ℂ) (input : ℂ → ComplexSpace (n + k))
    (E : LiftedEvaluation (displayedRaw F C γ scaleCoeff scaleRep sign α) D input)
    (z : ℂ) (hz : z ∈ D) (word : List (ComplexDerivativeSlot (n + k)))
    (s : ComplexDerivativeSlot (n + k)) (hs : s ∈ word)
    (hfree : ordinarySlotOpt s = none) :
    E.jet word z = 0 := by
  rw [displayedLeafRaw_jet F C γ scaleCoeff scaleRep sign α h h0 D input E z hz word]
  exact leafProjection_jet_free word _ (input z) s hs hfree

/-- Root-label raw jets are current-monomial jets at a transported room:
the displayed root raw is the current monomial, whose value at a
representative is that room's monomial value. -/
theorem displayedRootRaw_jet (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (sign : Bool) (α : PacketLabel m) (h : α.1.val = 0)
    (D : Set ℂ) (input : ℂ → ComplexSpace (n + k))
    (E : LiftedEvaluation (displayedRaw F C γ scaleCoeff scaleRep sign α) D input)
    (z : ℂ) (hz : z ∈ D) (word : List (ComplexDerivativeSlot (n + k))) :
    ∃ (sign' : Bool) (s : CurrentRoom C sign' C.firstBand),
      E.jet word z = complexIndependentJet word (s.monomialValue γ) (input z) := by
  have hraw : displayedRaw F C γ scaleCoeff scaleRep sign α = symmetricMonomial C γ :=
    displayedRaw_of_root F C γ scaleCoeff scaleRep sign α h
  obtain ⟨W, r, _, hzW, _, hlocal⟩ := E.locally_represented z hz
  have hjet := (hlocal z ⟨hzW, hz⟩).2 word
  let r' : (symmetricMonomial C γ).Representative :=
    cast (congrArg LiftedFunction.Representative hraw) r
  refine ⟨r'.1, r'.2, ?_⟩
  have hfun : (displayedRaw F C γ scaleCoeff scaleRep sign α).value r =
      r'.2.monomialValue γ := by
    funext y
    exact raw_value_of_eq hraw r y
  rw [hfun] at hjet
  exact hjet

/-- Root-label empty jets are current-monomial values at the input point. -/
theorem displayedRootRaw_jet_empty (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (sign : Bool) (α : PacketLabel m) (h : α.1.val = 0)
    (D : Set ℂ) (input : ℂ → ComplexSpace (n + k))
    (E : LiftedEvaluation (displayedRaw F C γ scaleCoeff scaleRep sign α) D input)
    (z : ℂ) (hz : z ∈ D) :
    ∃ (sign' : Bool) (s : CurrentRoom C sign' C.firstBand),
      E.jet [] z = s.monomialValue γ (input z) :=
  displayedRootRaw_jet F C γ scaleCoeff scaleRep sign α h D input E z hz []

/-- Transport a representative domain along a raw-function equality. -/
theorem domain_cast_eq {Tag : Type} {d : ℕ} {g k : LiftedFunction Tag d}
    (h : g = k) (r : g.Representative) :
    g.domain r = k.domain (cast (congrArg LiftedFunction.Representative h) r) := by
  subst h
  rfl

/-- Root-label evaluations see input points inside the transported room:
every later RemainderJets application needs this membership. -/
theorem displayedRootRoom_mem (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (sign : Bool) (α : PacketLabel m) (h : α.1.val = 0)
    (D : Set ℂ) (input : ℂ → ComplexSpace (n + k))
    (E : LiftedEvaluation (displayedRaw F C γ scaleCoeff scaleRep sign α) D input)
    (z : ℂ) (hz : z ∈ D) :
    ∃ s : (symmetricMonomial C γ).Representative,
      input z ∈ (symmetricMonomial C γ).domain s := by
  have hraw : displayedRaw F C γ scaleCoeff scaleRep sign α = symmetricMonomial C γ :=
    displayedRaw_of_root F C γ scaleCoeff scaleRep sign α h
  obtain ⟨W, r, _, hzW, _, hlocal⟩ := E.locally_represented z hz
  have hmem := (hlocal z ⟨hzW, hz⟩).1
  refine ⟨cast (congrArg LiftedFunction.Representative hraw) r, ?_⟩
  have hdom := domain_cast_eq hraw r
  rw [hdom] at hmem
  exact hmem

/-- Full-length-label evaluations see projected inputs inside the ordinary
coefficient domain. -/
theorem displayedLeafProj_mem (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (sign : Bool) (α : PacketLabel m) (h : α.1.val = m) (h0 : α.1.val ≠ 0)
    (D : Set ℂ) (input : ℂ → ComplexSpace (n + k))
    (E : LiftedEvaluation (displayedRaw F C γ scaleCoeff scaleRep sign α) D input)
    (z : ℂ) (hz : z ∈ D) :
    ordinaryProjection (input z) ∈ (displayedCoeff F C γ scaleCoeff scaleRep sign
      (castLeaf α h)).domain := by
  have hraw : displayedRaw F C γ scaleCoeff scaleRep sign α =
      ordinaryLifted Tag k
        (displayedCoeff F C γ scaleCoeff scaleRep sign (castLeaf α h)) :=
    displayedRaw_of_leaf F C γ scaleCoeff scaleRep sign α h h0
  obtain ⟨W, r, _, hzW, _, hlocal⟩ := E.locally_represented z hz
  have hmem := (hlocal z ⟨hzW, hz⟩).1
  have hdom := domain_cast_eq hraw r
  rw [hdom] at hmem
  exact hmem

/-- Band labels at band zero are root labels: the raw is the sign-symmetric
first-band monomial. (A band label `⟨j.castSucc, α⟩` has length `j.val`.) -/
theorem displayedRaw_band_root (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (sign : Bool) (j : Fin m) (α : Space j.val) (h0 : j.val = 0) :
    displayedRaw F C γ scaleCoeff scaleRep sign ⟨j.castSucc, α⟩ =
      symmetricMonomial C γ := by
  have h : (⟨j.castSucc, α⟩ : PacketLabel m).1.val = 0 := h0
  exact displayedRaw_of_root F C γ scaleCoeff scaleRep sign _ h

/-- `logPlusNorm` vanishes at zero. -/
theorem logPlusNorm_zero : logPlusNorm (0 : ℂ) = 0 := by
  unfold logPlusNorm
  simp

/-- One independent derivative of the displayed monomial multiplies by the
derivative of its scale exponent. The first step from eval jets toward
scale jets; full words follow by induction. -/
theorem displayedMonomial_slot {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {sign : Bool} {band : Fin m} (C : PacketCore Tag F n b)
    (R : CurrentRoom C sign band) (γ : Space m)
    (slot : ComplexDerivativeSlot (n + k)) {x : ComplexSpace (n + k)}
    (hx : x ∈ R.domain) :
    complexIndependentJet [slot] (R.monomialValue γ) x =
      R.monomialValue γ x * complexIndependentJet [slot]
        (fun y => -∑ i, (γ i : ℂ) * R.scaleValue i y) x := by
  have hexp : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => -∑ i, (γ i : ℂ) * R.scaleValue i y) R.domain := by
    apply ContDiffOn.neg
    apply ContDiffOn.sum
    intro i _
    exact contDiffOn_const.mul (R.scale_smooth i)
  show complexIndependentJet [slot]
      (fun y => Complex.exp (-∑ i, (γ i : ℂ) * R.scaleValue i y)) x = _
  exact independentJet_exp_slot R.domain_open hexp slot hx

/-- Every derivative of the monomial scale exponent is the same linear
combination of scale derivatives. -/
theorem displayedMonomial_exponent_jets {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {sign : Bool} {band : Fin m}
    (C : PacketCore Tag F n b)
    (R : CurrentRoom C sign band) (γ : Space m)
    (w : List (ComplexDerivativeSlot (n + k))) {x : ComplexSpace (n + k)}
    (hx : x ∈ R.domain) :
    complexIndependentJet w
        (fun y => -∑ i, (γ i : ℂ) * R.scaleValue i y) x =
      -∑ i, (γ i : ℂ) *
        complexIndependentJet w (R.scaleValue i) x := by
  have hterm : ∀ i : Fin m, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => (γ i : ℂ) * R.scaleValue i y) R.domain :=
    fun i => contDiffOn_const.mul (R.scale_smooth i)
  have hsum : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => ∑ i : Fin m, (γ i : ℂ) * R.scaleValue i y) R.domain :=
    ContDiffOn.sum fun i _ => hterm i
  rw [independentJet_neg R.domain_open hsum w hx]
  congr 1
  rw [independentJet_finset_sum R.domain_open (fun i _ => hterm i) w hx]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact independentJet_const_mul R.domain_open (R.scale_smooth i)
    (γ i : ℂ) w hx

/-- The monomial scale exponent is bounded by the weighted scale jets. -/
theorem displayedMonomial_exponent_norm {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {sign : Bool} {band : Fin m}
    (C : PacketCore Tag F n b)
    (R : CurrentRoom C sign band) (γ : Space m)
    (w : List (ComplexDerivativeSlot (n + k))) {x : ComplexSpace (n + k)}
    (hx : x ∈ R.domain) :
    ‖complexIndependentJet w
        (fun y => -∑ i, (γ i : ℂ) * R.scaleValue i y) x‖ ≤
      ∑ i, ‖(γ i : ℂ)‖ *
        ‖complexIndependentJet w (R.scaleValue i) x‖ := by
  rw [displayedMonomial_exponent_jets C R γ w hx, norm_neg]
  refine le_trans (norm_sum_le _ _) ?_
  refine Finset.sum_le_sum fun i _ => ?_
  exact le_of_eq (norm_mul _ _)

/-- One independent derivative of a current-room monomial is at most the
monomial times the weighted scale jets. -/
theorem displayedMonomial_slot_norm {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {sign : Bool} {band : Fin m}
    (C : PacketCore Tag F n b)
    (R : CurrentRoom C sign band) (γ : Space m)
    (slot : ComplexDerivativeSlot (n + k)) {x : ComplexSpace (n + k)}
    (hx : x ∈ R.domain) :
    ‖complexIndependentJet [slot] (R.monomialValue γ) x‖ ≤
      ‖R.monomialValue γ x‖ *
        ∑ i, ‖(γ i : ℂ)‖ *
          ‖complexIndependentJet [slot] (R.scaleValue i) x‖ := by
  have e := displayedMonomial_exponent_jets C R γ [slot] hx
  rw [displayedMonomial_slot _ R γ slot hx, norm_mul, e, norm_neg]
  exact mul_le_mul_of_nonneg_left
    (le_trans (norm_sum_le _ _)
      (Finset.sum_le_sum fun i _ => le_of_eq (norm_mul _ _)))
    (norm_nonneg _)

/-- Norm of a mapped complex list product is bounded by the product of norms. -/
theorem norm_list_prod_le {α : Type*} (l : List α) (f : α → ℂ) :
    ‖(l.map f).prod‖ ≤ (l.map fun a => ‖f a‖).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ih (norm_nonneg _)

/-- Norm of a Faà evaluation is bounded by the coefficient-weighted jet-norm
sums. Pure combinatorics: no input data. -/
theorem expJetEval_norm_le {d : ℕ}
    (terms : List (ℂ × List (List (ComplexDerivativeSlot d))))
    (h : ComplexSpace d → ℂ) (x : ComplexSpace d) :
    ‖expJetEval terms h x‖ ≤
      ((terms.map fun p => ‖p.1‖ *
        ((p.2.map fun u => ‖complexIndependentJet u h x‖).prod)).sum) := by
  unfold expJetEval
  refine le_trans (norm_list_sum_le_map _ _) ?_
  refine list_sum_le_sum_map _ _ _ fun p _ => ?_
  obtain ⟨c, us⟩ := p
  show ‖c * ((us.map fun u => complexIndependentJet u h x).prod)‖ ≤
    ‖c‖ * ((us.map fun u => ‖complexIndependentJet u h x‖).prod)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_list_prod_le _ _) (norm_nonneg _)

/-- Faà norm bound for a general exponential: every jet word is bounded by
the coefficient-weighted inner-jet sums times the exponential value. -/
theorem expJet_normBound {d : ℕ} (h : ComplexSpace d → ℂ)
    (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hh : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u h) y)
    (w : List (ComplexDerivativeSlot d)) {x : ComplexSpace d}
    (hx : x ∈ D) :
    ‖complexIndependentJet w (fun y => Complex.exp (h y)) x‖ ≤
      (((expJetForm w).map fun p => ‖p.1‖ *
        ((p.2.map fun u => ‖complexIndependentJet u h x‖).prod)).sum) *
        ‖Complex.exp (h x)‖ := by
  rw [expJetForm_correct w h D hD hh x hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (expJetEval_norm_le _ _ _) (norm_nonneg _)

/-- Faà norm bound for the displayed monomial: every jet word is bounded by
the coefficient-weighted scale-jet sums times the monomial value. Scale-jet
bounds themselves are the remaining input-data step. -/
theorem displayedMonomial_jet_normBound {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {sign : Bool} {band : Fin m}
    (C : PacketCore Tag F n b)
    (R : CurrentRoom C sign band) (γ : Space m)
    (w : List (ComplexDerivativeSlot (n + k))) {x : ComplexSpace (n + k)}
    (hx : x ∈ R.domain) :
    ‖complexIndependentJet w (R.monomialValue γ) x‖ ≤
      (((expJetForm w).map fun p => ‖p.1‖ *
        ((p.2.map fun u => ‖complexIndependentJet u
          (fun y => -∑ i, (γ i : ℂ) * R.scaleValue i y) x‖).prod)).sum) *
        ‖R.monomialValue γ x‖ := by
  have hE : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => -∑ i, (γ i : ℂ) * R.scaleValue i y) R.domain := by
    apply ContDiffOn.neg
    apply ContDiffOn.sum
    intro i _
    exact contDiffOn_const.mul (R.scale_smooth i)
  have hh : ∀ u y, y ∈ R.domain → DifferentiableAt ℝ
      (complexIndependentJet u
        (fun y => -∑ i, (γ i : ℂ) * R.scaleValue i y)) y :=
    smooth_jets_differentiable _ _ R.domain_open hE
  exact expJet_normBound _ _ R.domain_open hh w hx

/-- Faà splitting preserves the word-length bound: every produced word has
length at most one more than the uniform bound on the input words. -/
theorem expJetSplit_length_le {d : ℕ} (s₀ : ComplexDerivativeSlot d)
    (us : List (List (ComplexDerivativeSlot d))) (K : ℕ)
    (h : ∀ u ∈ us, u.length ≤ K)
    (vs : List (List (ComplexDerivativeSlot d)))
    (hvs : vs ∈ expJetSplit s₀ us)
    (v : List (ComplexDerivativeSlot d)) (hv : v ∈ vs) :
    v.length ≤ K + 1 := by
  revert vs v hv hvs h
  induction us with
  | nil =>
    intro h vs hvs v hv
    simp only [expJetSplit] at hvs
    exact False.elim (List.not_mem_nil hvs)
  | cons a as ih =>
    intro h vs hvs v hv
    simp only [expJetSplit, List.mem_cons] at hvs
    cases hvs with
    | inl heq =>
      rw [heq] at hv
      simp only [List.mem_cons] at hv
      cases hv with
      | inl heq2 =>
        rw [heq2]
        simp only [List.length_cons]
        exact Nat.succ_le_succ (h a (by simp))
      | inr hv => exact le_trans (h _ (List.mem_cons_of_mem _ hv)) (Nat.le_succ _)
    | inr hvs =>
      obtain ⟨rest, hrest, heq⟩ := List.mem_map.mp hvs
      have heq' : vs = a :: rest := heq.symm
      rw [heq'] at hv
      simp only [List.mem_cons] at hv
      cases hv with
      | inl heq2 =>
        rw [heq2]
        exact le_trans (h a (by simp)) (Nat.le_succ _)
      | inr hv =>
        exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) rest hrest v hv

/-- Every word in the Faà normal form is no longer than the input word. -/
theorem expJetForm_length_le {d : ℕ} (w : List (ComplexDerivativeSlot d)) :
    ∀ p ∈ expJetForm w, ∀ u ∈ p.2, u.length ≤ w.length := by
  induction w with
  | nil =>
    intro p hp u hu
    simp only [expJetForm, List.mem_singleton] at hp
    obtain rfl := hp
    exact False.elim (List.not_mem_nil hu)
  | cons s₀ ss ih =>
    intro p hp u hu
    simp only [expJetForm] at hp
    rw [List.mem_flatMap] at hp
    obtain ⟨⟨c, us⟩, hmem, hp⟩ := hp
    simp only [List.mem_append, List.mem_map] at hp
    rcases hp with ⟨vs, hvs, rfl⟩ | hp'
    · exact expJetSplit_length_le s₀ us ss.length
        (fun x hx => ih _ hmem x hx) vs hvs u hu
    · simp only [List.mem_singleton] at hp'
      subst hp'
      simp only [List.mem_append] at hu
      rcases hu with hu | hu
      · exact le_trans (ih _ hmem _ hu) (Nat.le_succ _)
      · simp only [List.mem_singleton] at hu
        subst hu
        simp

/-- Transport a representative tag along a raw-function equality. -/
theorem tag_cast_eq {Tag : Type} {d : ℕ} {g k : LiftedFunction Tag d}
    (h : g = k) (r : g.Representative) :
    g.tag r = k.tag (cast (congrArg LiftedFunction.Representative h) r) := by
  subst h
  rfl

/-- Band-zero evals come with their transported room, representative tag,
domain membership and jet identity in one package. -/
theorem displayedBandZeroRep (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (sign : Bool) (j : Fin m) (hj : j.val = 0) (α : Space j.val)
    (D : Set ℂ) (input : ℂ → ComplexSpace (n + k))
    (Eraw : LiftedEvaluation
      (displayedRaw F C γ scaleCoeff scaleRep sign ⟨j.castSucc, α⟩) D input)
    (z : ℂ) (hz : z ∈ D) :
    ∃ (s : (symmetricMonomial C γ).Representative)
      (r : (displayedRaw F C γ scaleCoeff scaleRep sign
        ⟨j.castSucc, α⟩).Representative),
      s = cast (congrArg LiftedFunction.Representative
        (displayedRaw_band_root F C γ scaleCoeff scaleRep sign j α hj)) r ∧
      (displayedRaw F C γ scaleCoeff scaleRep sign ⟨j.castSucc, α⟩).tag r =
        Eraw.lift ∧
      input z ∈ s.2.domain ∧
      (∀ word : List (ComplexDerivativeSlot (n + k)),
        Eraw.jet word z =
          complexIndependentJet word (s.2.monomialValue γ) (input z)) := by
  have hraw : displayedRaw F C γ scaleCoeff scaleRep sign ⟨j.castSucc, α⟩ =
      symmetricMonomial C γ :=
    displayedRaw_band_root F C γ scaleCoeff scaleRep sign j α hj
  obtain ⟨W, r, _, hzW, htag, hlocal⟩ := Eraw.locally_represented z hz
  have hmem : input z ∈
      (displayedRaw F C γ scaleCoeff scaleRep sign ⟨j.castSucc, α⟩).domain r :=
    (hlocal z ⟨hzW, hz⟩).1
  refine ⟨cast (congrArg LiftedFunction.Representative hraw) r, r, rfl, htag, ?_, ?_⟩
  · have hdom := domain_cast_eq hraw r
    rw [hdom] at hmem
    exact hmem
  · intro word
    have hjet := (hlocal z ⟨hzW, hz⟩).2 word
    have hfun : (displayedRaw F C γ scaleCoeff scaleRep sign
        ⟨j.castSucc, α⟩).value r =
        (cast (congrArg LiftedFunction.Representative hraw) r).2.monomialValue γ := by
      funext y
      exact raw_value_of_eq hraw r y
    rw [hfun] at hjet
    exact hjet

/-- Faà-weighted scale constant from the logarithm bound. -/
def displayedScaleJetConst (Blog : ℝ) (u : List (ComplexDerivativeSlot (n + k))) : ℝ :=
  (((expJetForm u).map fun p => ‖p.1‖ *
    ((p.2.map fun _ => Blog).prod)).sum) * Real.exp Blog

/-- Weighted scale-jet constant for the monomial exponent. -/
def displayedExponentJetConst (γ : Space m) (Blog : ℝ)
    (u : List (ComplexDerivativeSlot (n + k))) : ℝ :=
  ∑ l, ‖((γ l : ℂ))‖ * displayedScaleJetConst Blog u

/-- Monomial jet constant: Faà weights over exponent-jet constants times the
monomial-value bound. -/
def displayedMonomialJetConst (γ : Space m) (Blog : ℝ)
    (w : List (ComplexDerivativeSlot (n + k))) : ℝ :=
  (((expJetForm w).map fun p => ‖p.1‖ *
    ((p.2.map fun u => displayedExponentJetConst γ Blog u).prod)).sum) *
    Real.exp ((∑ l, ‖((γ l : ℂ))‖) * Real.exp Blog)

/-- Input data for monomial bounds: uniform logarithm-jet bounds on every
band room at test inputs (via seed evaluations, staying room-free). -/
structure DisplayedMonomialInput (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {Q : PacketRequest m n k b}
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b
      (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) ι)
    (E : ∀ i, PacketEvaluation (displayedCore F C γ scaleCoeff scaleRep)
      (A.test i))
    (threshold : RateThreshold m := A.threshold) where
  K : ℕ
  scope_covers : ∀ w ∈
    (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).derivatives,
    w.length ≤ K
  Blog : ℝ
  Blog_nonneg : 0 ≤ Blog
  logBound : ∀ (i : ι) (sign : Bool) (j : Fin m) (l : Fin m)
    (u : List (ComplexDerivativeSlot (n + k))),
    u.length ≤ K →
    ∀ z : ℂ, z ∈ ((A.test i).geometry.room sign j).domain →
    threshold.Ready (A.test i).path z.re →
    ‖((E i).logarithm sign j l).jet u z‖ ≤ Blog

/-- Room logarithm jets agree with seed-eval logarithm jets under matching
lifts. The bridge from transported rooms to input data. -/
theorem displayedLogrep_jet_agree (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation (displayedCore F C γ scaleCoeff scaleRep)
      (A.test i))
    (i : ι) (sign : Bool) (j : Fin m) (l : Fin m)
    (u : List (ComplexDerivativeSlot (n + k)))
    (s : CurrentRoom C sign j)
    (z : ℂ) (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (hmem : (A.test i).input z ∈ s.domain)
    (hsLift : s.lift = ((E i).logarithm sign j l).lift) :
    complexIndependentJet u
        ((C.logarithm sign j l).value (s.logarithm l))
        ((A.test i).input z) =
      ((E i).logarithm sign j l).jet u z := by
  obtain ⟨W, rE, _, hzW, htagE, hlocal⟩ :=
    ((E i).logarithm sign j l).locally_represented z hz
  have hmemE : (A.test i).input z ∈
      (C.logarithm sign j l).domain rE :=
    (hlocal z ⟨hzW, hz⟩).1
  have hjetE := (hlocal z ⟨hzW, hz⟩).2 u
  have hsame : (C.logarithm sign j l).tag (s.logarithm l) =
      ((E i).logarithm sign j l).lift :=
    (CurrentRoom.logarithm_lift s l).trans hsLift
  have hmemS : (A.test i).input z ∈
      (C.logarithm sign j l).domain (s.logarithm l) :=
    ((s.mem_domain _).mp hmem).1 l
  have hagree := Hilbert16.PacketCalculus.representative_jet_eq
    (C.logarithm sign j l)
    (⟨s.logarithm l, hmemS, hsame⟩ :
      RepresentativeAt (C.logarithm sign j l)
        ((E i).logarithm sign j l).lift ((A.test i).input z))
    (⟨rE, hmemE, htagE⟩ :
      RepresentativeAt (C.logarithm sign j l)
        ((E i).logarithm sign j l).lift ((A.test i).input z)) u
  exact hagree.trans hjetE.symm

/-- `logPlusNorm` is bounded by the norm. -/
theorem logPlusNorm_le_norm (z : ℂ) : logPlusNorm z ≤ ‖z‖ := by
  unfold logPlusNorm
  rcases le_total ‖z‖ 1 with h | h
  · rw [max_eq_left h, Real.log_one]
    exact norm_nonneg z
  · rw [max_eq_right h]
    have hpos : (0 : ℝ) < ‖z‖ := lt_of_lt_of_le zero_lt_one h
    have hlog := Real.log_le_sub_one_of_pos hpos
    linarith [norm_nonneg z]

/-- Nonnegativity of a mapped real list product. -/
theorem list_map_prod_nonneg {α : Type*} (l : List α) (f : α → ℝ)
    (h : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_nonneg (h a (by simp))
      (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

/-- Pointwise-bounded mapped real products. -/
theorem list_map_prod_le {α : Type*} (l : List α) (f g : α → ℝ)
    (hf : ∀ a ∈ l, 0 ≤ f a) (hle : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).prod ≤ (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    have hfa : 0 ≤ f a := hf a (by simp)
    have hga : 0 ≤ g a := le_trans hfa (hle a (by simp))
    have hprod : 0 ≤ (l.map f).prod :=
      list_map_prod_nonneg l f
        (fun b hb => hf b (List.mem_cons_of_mem _ hb))
    exact mul_le_mul (hle a (by simp))
      (ih (fun b hb => hf b (List.mem_cons_of_mem _ hb))
        (fun b hb => hle b (List.mem_cons_of_mem _ hb)))
      hprod hga

/-- Nonnegativity of a mapped real list sum. -/
theorem list_map_sum_nonneg {α : Type*} (l : List α) (f : α → ℝ)
    (h : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (h a (by simp))
      (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

/-- Scale jets via the seed logarithm bounds: each scale is the exponential
of its room logarithm, whose jets are the seed-eval logarithm jets (by
`displayedLogrep_jet_agree`), uniformly bounded by `Blog`.
Source: 04-calculus.tex:337–354. -/
theorem displayedScaleJet_normBound (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {Q : PacketRequest m n k b}
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b
      (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) ι)
    (E : ∀ i, PacketEvaluation (displayedCore F C γ scaleCoeff scaleRep)
      (A.test i))
    {T_raw : RateThreshold m}
    (Hin : DisplayedMonomialInput F C γ scaleCoeff scaleRep R ι A E T_raw)
    (i : ι) (sign : Bool) (j : Fin m) (l : Fin m)
    (u : List (ComplexDerivativeSlot (n + k)))
    (hu : u.length ≤ Hin.K)
    (s : CurrentRoom C sign j)
    (z : ℂ) (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (hmem : (A.test i).input z ∈ s.domain)
    (hsLift : s.lift = ((E i).logarithm sign j l).lift)
    (hr : T_raw.Ready (A.test i).path z.re) :
    ‖complexIndependentJet u (s.scaleValue l) ((A.test i).input z)‖ ≤
      (((expJetForm u).map fun p => ‖p.1‖ *
        ((p.2.map fun _ => Hin.Blog).prod)).sum) *
        ‖s.scaleValue l ((A.test i).input z)‖ := by
  have hlog : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => (C.logarithm sign j l).value (s.logarithm l) y)
      s.domain :=
    ((C.logarithm sign j l).smooth (s.logarithm l)).mono
      (fun x hx => ((s.mem_domain x).mp hx).1 l)
  have hh : ∀ v y, y ∈ s.domain → DifferentiableAt ℝ
      (complexIndependentJet v
        (fun y => (C.logarithm sign j l).value (s.logarithm l) y)) y :=
    smooth_jets_differentiable _ _ s.domain_open hlog
  have hjets : ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ Hin.K →
      ‖complexIndependentJet v
        (fun y => (C.logarithm sign j l).value (s.logarithm l) y)
        ((A.test i).input z)‖ ≤ Hin.Blog := by
    intro v hv
    rw [displayedLogrep_jet_agree F C γ scaleCoeff scaleRep _ ι A E i sign j l v s z
      hz hmem hsLift]
    exact Hin.logBound i sign j l v hv z hz hr
  have hbound := expJet_normBound
    (fun y => (C.logarithm sign j l).value (s.logarithm l) y)
    s.domain s.domain_open hh u hmem
  have hscale : (fun y => Complex.exp
      ((C.logarithm sign j l).value (s.logarithm l) y)) =
      s.scaleValue l := rfl
  rw [hscale] at hbound
  refine le_trans hbound (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine list_sum_le_sum_map _ _ _ fun p hp => ?_
  show ‖p.1‖ *
      ((p.2.map fun v => ‖complexIndependentJet v
        (fun y => (C.logarithm sign j l).value (s.logarithm l) y)
        ((A.test i).input z)‖).prod) ≤
    ‖p.1‖ * ((p.2.map fun _ => Hin.Blog).prod)
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine list_map_prod_le _ _ _ ?_ ?_
  · intro v _
    exact norm_nonneg _
  · intro v hv
    exact hjets v (le_trans (expJetForm_length_le u p hp v hv) hu)

/-- Room scales are bounded by the exponential of the logarithm bound:
the `[]`-jet is the logarithm value itself. -/
theorem displayedScale_norm_le (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {Q : PacketRequest m n k b}
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b
      (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) ι)
    (E : ∀ i, PacketEvaluation (displayedCore F C γ scaleCoeff scaleRep)
      (A.test i))
    {T_raw : RateThreshold m}
    (Hin : DisplayedMonomialInput F C γ scaleCoeff scaleRep R ι A E T_raw)
    (i : ι) (sign : Bool) (j : Fin m) (l : Fin m)
    (s : CurrentRoom C sign j)
    (z : ℂ) (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (hmem : (A.test i).input z ∈ s.domain)
    (hsLift : s.lift = ((E i).logarithm sign j l).lift)
    (hr : T_raw.Ready (A.test i).path z.re) :
    ‖s.scaleValue l ((A.test i).input z)‖ ≤ Real.exp Hin.Blog := by
  have hlog : ‖complexIndependentJet []
      (fun y => (C.logarithm sign j l).value (s.logarithm l) y)
      ((A.test i).input z)‖ ≤ Hin.Blog := by
    rw [displayedLogrep_jet_agree F C γ scaleCoeff scaleRep _ ι A E i sign j l [] s z
      hz hmem hsLift]
    exact Hin.logBound i sign j l [] (by simp) z hz hr
  have hval : ‖(C.logarithm sign j l).value (s.logarithm l)
      ((A.test i).input z)‖ ≤ Hin.Blog := hlog
  show ‖Complex.exp ((C.logarithm sign j l).value (s.logarithm l)
    ((A.test i).input z))‖ ≤ Real.exp Hin.Blog
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr (le_trans (Complex.re_le_norm _) hval)

/-- Scale jets bounded by the explicit Faà constant. -/
theorem displayedScaleJet_normConst (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {Q : PacketRequest m n k b}
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b
      (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) ι)
    (E : ∀ i, PacketEvaluation (displayedCore F C γ scaleCoeff scaleRep)
      (A.test i))
    {T_raw : RateThreshold m}
    (Hin : DisplayedMonomialInput F C γ scaleCoeff scaleRep R ι A E T_raw)
    (i : ι) (sign : Bool) (j : Fin m) (l : Fin m)
    (u : List (ComplexDerivativeSlot (n + k)))
    (hu : u.length ≤ Hin.K)
    (s : CurrentRoom C sign j)
    (z : ℂ) (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (hmem : (A.test i).input z ∈ s.domain)
    (hsLift : s.lift = ((E i).logarithm sign j l).lift)
    (hr : T_raw.Ready (A.test i).path z.re) :
    ‖complexIndependentJet u (s.scaleValue l) ((A.test i).input z)‖ ≤
      displayedScaleJetConst Hin.Blog u := by
  have h := displayedScaleJet_normBound F C γ scaleCoeff scaleRep R ι A E Hin
    i sign j l u hu s z hz hmem hsLift hr
  have hs := displayedScale_norm_le F C γ scaleCoeff scaleRep R ι A E Hin
    i sign j l s z hz hmem hsLift hr
  have hS : 0 ≤ (((expJetForm u).map fun p => ‖p.1‖ *
      ((p.2.map fun _ => Hin.Blog).prod)).sum) :=
    list_map_sum_nonneg _ _ fun p _ =>
      mul_nonneg (norm_nonneg _)
        (list_map_prod_nonneg _ _ fun _ _ => Hin.Blog_nonneg)
  unfold displayedScaleJetConst
  exact le_trans h (mul_le_mul_of_nonneg_left hs hS)

/-- Monomial exponent jets bounded by the weighted scale constant for any
exponent vector `μ : Space m`. -/
theorem displayedExponentJet_normConst (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {Q : PacketRequest m n k b}
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b
      (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) ι)
    (E : ∀ i, PacketEvaluation (displayedCore F C γ scaleCoeff scaleRep)
      (A.test i))
    {T_raw : RateThreshold m}
    (Hin : DisplayedMonomialInput F C γ scaleCoeff scaleRep R ι A E T_raw)
    (i : ι) (sign : Bool) (j : Fin m) (μ : Space m)
    (u : List (ComplexDerivativeSlot (n + k))) (hu : u.length ≤ Hin.K)
    (s : CurrentRoom C sign j)
    (z : ℂ) (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (hmem : (A.test i).input z ∈ s.domain)
    (hsLift : s.lift = (E i).lift sign j)
    (hr : T_raw.Ready (A.test i).path z.re) :
    ‖complexIndependentJet u
      (fun y => -∑ l, (μ l : ℂ) * s.scaleValue l y)
      ((A.test i).input z)‖ ≤
      displayedExponentJetConst μ Hin.Blog u := by
  have hsLog : ∀ l, s.lift = ((E i).logarithm sign j l).lift :=
    fun l => hsLift.trans ((E i).logarithm_lift sign j l).symm
  have h := displayedMonomial_exponent_norm C s μ u hmem
  refine le_trans h ?_
  unfold displayedExponentJetConst
  refine Finset.sum_le_sum fun l _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact displayedScaleJet_normConst F C γ scaleCoeff scaleRep R ι A E Hin
    i sign j l u hu s z hz hmem (hsLog l) hr

/-- The monomial value is bounded by the exponential of the weighted scales. -/
theorem displayedMonomial_norm_le (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {Q : PacketRequest m n k b}
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b
      (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) ι)
    (E : ∀ i, PacketEvaluation (displayedCore F C γ scaleCoeff scaleRep)
      (A.test i))
    {T_raw : RateThreshold m}
    (Hin : DisplayedMonomialInput F C γ scaleCoeff scaleRep R ι A E T_raw)
    (i : ι) (sign : Bool) (j : Fin m) (μ : Space m)
    (s : CurrentRoom C sign j)
    (z : ℂ) (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (hmem : (A.test i).input z ∈ s.domain)
    (hsLift : s.lift = (E i).lift sign j)
    (hr : T_raw.Ready (A.test i).path z.re) :
    ‖s.monomialValue μ ((A.test i).input z)‖ ≤
      Real.exp ((∑ l, ‖((μ l : ℂ))‖) * Real.exp Hin.Blog) := by
  have hsLog : ∀ l, s.lift = ((E i).logarithm sign j l).lift :=
    fun l => hsLift.trans ((E i).logarithm_lift sign j l).symm
  have hscales : ∀ l, ‖s.scaleValue l ((A.test i).input z)‖ ≤
      Real.exp Hin.Blog := fun l =>
    displayedScale_norm_le F C γ scaleCoeff scaleRep R ι A E Hin
      i sign j l s z hz hmem (hsLog l) hr
  show ‖Complex.exp (-∑ l, (μ l : ℂ) * s.scaleValue l
    ((A.test i).input z))‖ ≤ _
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  calc (-∑ l, (μ l : ℂ) * s.scaleValue l ((A.test i).input z)).re
      ≤ ‖-∑ l, (μ l : ℂ) * s.scaleValue l ((A.test i).input z)‖ :=
        Complex.re_le_norm _
    _ = ‖∑ l, (μ l : ℂ) * s.scaleValue l ((A.test i).input z)‖ := by
        rw [norm_neg]
    _ ≤ ∑ l, ‖(μ l : ℂ) * s.scaleValue l ((A.test i).input z)‖ :=
        norm_sum_le _ _
    _ = ∑ l, ‖(μ l : ℂ)‖ * ‖s.scaleValue l ((A.test i).input z)‖ := by
        congr 1
        ext l
        exact norm_mul _ _
    _ ≤ ∑ l, ‖(μ l : ℂ)‖ * Real.exp Hin.Blog :=
        Finset.sum_le_sum fun l _ =>
          mul_le_mul_of_nonneg_left (hscales l) (norm_nonneg _)
    _ = (∑ l, ‖((μ l : ℂ))‖) * Real.exp Hin.Blog := by
        rw [Finset.sum_mul]

/-- Monomial jets bounded by the explicit constant: Faà over exponent jets
times the monomial-value bound. -/
theorem displayedMonomialJet_normConst (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {Q : PacketRequest m n k b}
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b
      (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) ι)
    (E : ∀ i, PacketEvaluation (displayedCore F C γ scaleCoeff scaleRep)
      (A.test i))
    {T_raw : RateThreshold m}
    (Hin : DisplayedMonomialInput F C γ scaleCoeff scaleRep R ι A E T_raw)
    (i : ι) (sign : Bool) (j : Fin m) (μ : Space m)
    (w : List (ComplexDerivativeSlot (n + k))) (hw : w.length ≤ Hin.K)
    (s : CurrentRoom C sign j)
    (z : ℂ) (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (hmem : (A.test i).input z ∈ s.domain)
    (hsLift : s.lift = (E i).lift sign j)
    (hr : T_raw.Ready (A.test i).path z.re) :
    ‖complexIndependentJet w (s.monomialValue μ) ((A.test i).input z)‖ ≤
      displayedMonomialJetConst μ Hin.Blog w := by
  have hmono := displayedMonomial_jet_normBound C s μ w hmem
  have hval := displayedMonomial_norm_le F C γ scaleCoeff scaleRep R ι A E Hin
    i sign j μ s z hz hmem hsLift hr
  unfold displayedMonomialJetConst
  have hS' : 0 ≤ (((expJetForm w).map fun p => ‖p.1‖ *
      ((p.2.map fun u => displayedExponentJetConst μ Hin.Blog u).prod)).sum) := by
    refine list_map_sum_nonneg _ _ fun p _ => ?_
    refine mul_nonneg (norm_nonneg _) ?_
    refine list_map_prod_nonneg _ _ fun u _ => ?_
    unfold displayedExponentJetConst
    refine Finset.sum_nonneg fun l _ => ?_
    refine mul_nonneg (norm_nonneg _) ?_
    unfold displayedScaleJetConst
    refine mul_nonneg ?_ (Real.exp_nonneg _)
    refine list_map_sum_nonneg _ _ fun q _ => ?_
    exact mul_nonneg (norm_nonneg _)
      (list_map_prod_nonneg _ _ fun _ _ => Hin.Blog_nonneg)
  refine le_trans hmono (mul_le_mul ?_ hval (norm_nonneg _) hS')
  refine list_sum_le_sum_map _ _ _ fun p hp => ?_
  show ‖p.1‖ *
      ((p.2.map fun u => ‖complexIndependentJet u
        (fun y => -∑ l, (μ l : ℂ) * s.scaleValue l y)
        ((A.test i).input z)‖).prod) ≤
    ‖p.1‖ * ((p.2.map fun u =>
      displayedExponentJetConst μ Hin.Blog u).prod)
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine list_map_prod_le _ _ _ ?_ ?_
  · intro v _
    exact norm_nonneg _
  · intro v hv
    exact displayedExponentJet_normConst F C γ scaleCoeff scaleRep R ι A E
      Hin i sign j μ v
      (le_trans (expJetForm_length_le w p hp v hv) hw)
      s z hz hmem hsLift hr

/-- `logPlusNorm` form of the monomial jet constant. -/
theorem displayedMonomial_logConst (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {Q : PacketRequest m n k b}
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b
      (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) ι)
    (E : ∀ i, PacketEvaluation (displayedCore F C γ scaleCoeff scaleRep)
      (A.test i))
    {T_raw : RateThreshold m}
    (Hin : DisplayedMonomialInput F C γ scaleCoeff scaleRep R ι A E T_raw)
    (i : ι) (sign : Bool) (j : Fin m) (μ : Space m)
    (w : List (ComplexDerivativeSlot (n + k))) (hw : w.length ≤ Hin.K)
    (s : CurrentRoom C sign j)
    (z : ℂ) (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (hmem : (A.test i).input z ∈ s.domain)
    (hsLift : s.lift = (E i).lift sign j)
    (hr : T_raw.Ready (A.test i).path z.re) :
    logPlusNorm (complexIndependentJet w (s.monomialValue μ)
      ((A.test i).input z)) ≤
      displayedMonomialJetConst μ Hin.Blog w := by
  refine le_trans (logPlusNorm_le_norm _) ?_
  exact displayedMonomialJet_normConst F C γ scaleCoeff scaleRep R ι A E Hin
    i sign j μ w hw s z hz hmem hsLift hr

/-- At band zero the exceptional constant vanishes. -/
theorem displayedEnteringExceptional_zero (P : FreePath F) (j : Fin m)
    (hj : j.val = 0) : P.enteringExceptional j = 0 := by
  unfold FreePath.enteringExceptional
  rw [dif_neg (by omega)]

/-- The scale jet constant is nonnegative when `0 ≤ Blog`. -/
theorem displayedScaleJetConst_nonneg (Blog : ℝ) (hB : 0 ≤ Blog)
    (u : List (ComplexDerivativeSlot (n + k))) :
    0 ≤ displayedScaleJetConst Blog u := by
  unfold displayedScaleJetConst
  refine mul_nonneg ?_ (Real.exp_nonneg _)
  refine list_map_sum_nonneg _ _ fun q _ => ?_
  exact mul_nonneg (norm_nonneg _)
    (list_map_prod_nonneg _ _ fun _ _ => hB)

/-- The exponent jet constant is nonnegative when `0 ≤ Blog`. -/
theorem displayedExponentJetConst_nonneg (μ : Space m) (Blog : ℝ)
    (hB : 0 ≤ Blog) (u : List (ComplexDerivativeSlot (n + k))) :
    0 ≤ displayedExponentJetConst μ Blog u := by
  unfold displayedExponentJetConst
  refine Finset.sum_nonneg fun l _ => ?_
  exact mul_nonneg (norm_nonneg _) (displayedScaleJetConst_nonneg Blog hB u)

/-- The monomial jet constant is nonnegative. -/
theorem displayedMonomialJetConst_nonneg (γ : Space m) (Blog : ℝ)
    (hB : 0 ≤ Blog) (w : List (ComplexDerivativeSlot (n + k))) :
    0 ≤ displayedMonomialJetConst γ Blog w := by
  unfold displayedMonomialJetConst
  refine mul_nonneg ?_ (Real.exp_nonneg _)
  refine list_map_sum_nonneg _ _ fun p _ => ?_
  exact mul_nonneg (norm_nonneg _)
    (list_map_prod_nonneg _ _ fun u _ =>
      displayedExponentJetConst_nonneg γ Blog hB u)

/-- Clearing earlier coordinates in `tailExponent γ j` does not increase the
complex norm of any coordinate. -/
theorem tailExponent_norm_le (γ : Space m) (j : Fin m) (l : Fin m) :
    ‖((tailExponent γ j l : ℂ))‖ ≤ ‖((γ l : ℂ))‖ := by
  unfold tailExponent
  split_ifs
  · simp
  · exact le_rfl

/-- The exponent jet constant for `tailExponent γ j` is dominated by that for `γ`. -/
theorem displayedExponentJetConst_tailExponent_le (γ : Space m) (j : Fin m)
    (Blog : ℝ) (hB : 0 ≤ Blog) (u : List (ComplexDerivativeSlot (n + k))) :
    displayedExponentJetConst (tailExponent γ j) Blog u ≤
      displayedExponentJetConst γ Blog u := by
  unfold displayedExponentJetConst
  refine Finset.sum_le_sum fun l _ => ?_
  exact mul_le_mul_of_nonneg_right (tailExponent_norm_le γ j l)
    (displayedScaleJetConst_nonneg Blog hB u)

/-- The monomial jet constant for `tailExponent γ j` is dominated by that for `γ`. -/
theorem displayedMonomialJetConst_tailExponent_le (γ : Space m) (j : Fin m)
    (Blog : ℝ) (hB : 0 ≤ Blog) (w : List (ComplexDerivativeSlot (n + k))) :
    displayedMonomialJetConst (tailExponent γ j) Blog w ≤
      displayedMonomialJetConst γ Blog w := by
  unfold displayedMonomialJetConst
  have hsum_nn : 0 ≤ (((expJetForm w).map fun p => ‖p.1‖ *
      ((p.2.map fun u => displayedExponentJetConst (tailExponent γ j) Blog u).prod)).sum) := by
    refine list_map_sum_nonneg _ _ fun p _ => ?_
    exact mul_nonneg (norm_nonneg _)
      (list_map_prod_nonneg _ _ fun u _ =>
        displayedExponentJetConst_nonneg (tailExponent γ j) Blog hB u)
  have hsum_le : (((expJetForm w).map fun p => ‖p.1‖ *
      ((p.2.map fun u => displayedExponentJetConst (tailExponent γ j) Blog u).prod)).sum) ≤
      (((expJetForm w).map fun p => ‖p.1‖ *
      ((p.2.map fun u => displayedExponentJetConst γ Blog u).prod)).sum) := by
    refine list_sum_le_sum_map _ _ _ fun p _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine list_map_prod_le _ _ _
      (fun u _ => displayedExponentJetConst_nonneg (tailExponent γ j) Blog hB u)
      (fun u _ => displayedExponentJetConst_tailExponent_le γ j Blog hB u)
  have hexp_le : Real.exp ((∑ l, ‖((tailExponent γ j l : ℂ))‖) * Real.exp Blog) ≤
      Real.exp ((∑ l, ‖((γ l : ℂ))‖) * Real.exp Blog) := by
    refine Real.exp_le_exp.mpr ?_
    refine mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum fun l _ => tailExponent_norm_le γ j l)
      (Real.exp_nonneg _)
  exact mul_le_mul hsum_le hexp_le (Real.exp_nonneg _)
    (le_trans hsum_nn hsum_le)

/-- A shared constant dominates the monomial jet constant over a finite
derivative set. -/
theorem displayedMonomialConst_exists (γ : Space m) (Blog : ℝ)
    (S : Finset (List (ComplexDerivativeSlot (n + k)))) :
    ∃ C0, 0 ≤ C0 ∧
      ∀ w ∈ S, displayedMonomialJetConst γ Blog w ≤ C0 := by
  refine Finset.induction_on S ?_ ?_
  · exact ⟨0, le_rfl, fun w hw => absurd hw (Finset.notMem_empty w)⟩
  · intro a s _ ih
    obtain ⟨C, hC0, hC⟩ := ih
    refine ⟨max C (displayedMonomialJetConst γ Blog a),
      le_trans hC0 (le_max_left _ _), fun w hw => ?_⟩
    simp only [Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · exact le_max_right _ _
    · exact le_trans (hC w hw) (le_max_left _ _)

/-- Band-zero evals come with a transported room at `(sign, C.firstBand)`
whose lift matches, at the packet-evaluation level over the displayed core. -/
theorem displayedBandZeroRep_core (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {Q : PacketRequest m n k b}
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b
      (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) ι)
    (E : ∀ i, PacketEvaluation (displayedCore F C γ scaleCoeff scaleRep)
      (A.test i))
    (i : ι) (sign : Bool) (j : Fin m) (hj : j.val = 0) (α : Space j.val)
    (z : ℂ) (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (hzD : z ∈ (E i).domain sign ⟨j.castSucc, α⟩) :
    ∃ s : CurrentRoom C sign C.firstBand,
      s.lift = (E i).lift sign C.firstBand ∧
      (A.test i).input z ∈ s.domain ∧
      ∀ word, ((E i).raw sign ⟨j.castSucc, α⟩).jet word z =
        complexIndependentJet word (s.monomialValue γ)
          ((A.test i).input z) := by
  have e : (displayedCore F C γ scaleCoeff scaleRep).raw sign ⟨j.castSucc, α⟩ =
      displayedRaw F C γ scaleCoeff scaleRep sign ⟨j.castSucc, α⟩ := rfl
  have hraw' : (displayedCore F C γ scaleCoeff scaleRep).raw sign
      ⟨j.castSucc, α⟩ = symmetricMonomial C γ :=
    e.trans (displayedRaw_band_root F C γ scaleCoeff scaleRep sign j α hj)
  have hjF : j = C.firstBand := Fin.ext (hj.trans C.firstBand_zero.symm)
  have hzF : z ∈ ((A.test i).geometry.room sign C.firstBand).domain := hjF ▸ hz
  obtain ⟨W_s, s_disp, _, hzWs, hsLift, hlocalS⟩ :=
    bandMonomial_local_coverage (E i) sign C.firstBand γ z hzF
  let s : CurrentRoom C sign C.firstBand :=
    { lift := s_disp.lift
      logarithm := s_disp.logarithm
      background := s_disp.background
      logarithm_lift := s_disp.logarithm_lift
      background_lift := s_disp.background_lift }
  have hmemS : (A.test i).input z ∈ s.domain := hlocalS z ⟨hzWs, hzF⟩
  have hsLift' : s.lift = (E i).lift sign C.firstBand := hsLift
  have hsRaw : s.lift = ((E i).raw sign ⟨j.castSucc, α⟩).lift := by
    rw [hsLift', (E i).raw_lift sign j α, hjF]
  obtain ⟨W, r, _, hzW, htag, hlocal⟩ :=
    ((E i).raw sign ⟨j.castSucc, α⟩).locally_represented z hzD
  have hmemR : (A.test i).input z ∈
      ((displayedCore F C γ scaleCoeff scaleRep).raw sign
        ⟨j.castSucc, α⟩).domain r :=
    (hlocal z ⟨hzW, hzD⟩).1
  let r' : (symmetricMonomial C γ).Representative :=
    cast (congrArg LiftedFunction.Representative hraw') r
  have hmemR' : (A.test i).input z ∈ (symmetricMonomial C γ).domain r' := by
    rw [← domain_cast_eq hraw' r]
    exact hmemR
  have htag' : (symmetricMonomial C γ).tag r' =
      ((E i).raw sign ⟨j.castSucc, α⟩).lift := by
    rw [← tag_cast_eq hraw' r]
    exact htag
  refine ⟨s, hsLift', hmemS, ?_⟩
  intro word
  have hjet := (hlocal z ⟨hzW, hzD⟩).2 word
  have hfun : ((displayedCore F C γ scaleCoeff scaleRep).raw sign
      ⟨j.castSucc, α⟩).value r =
      (symmetricMonomial C γ).value r' := by
    funext y
    exact raw_value_of_eq hraw' r y
  rw [hfun] at hjet
  have hagree := Hilbert16.PacketCalculus.representative_jet_eq
    (symmetricMonomial C γ)
    ⟨r', hmemR', htag'⟩
    ⟨⟨sign, s⟩, hmemS, hsRaw⟩
    word
  exact hjet.trans hagree

/-- Positive on-path band evals (`j.val ≠ 0` and `labelAgrees γ ⟨j.castSucc, α⟩`)
come with a transported room at `(sign, j)` whose lift matches, representing
`bandMonomial C sign j (tailExponent γ j)`. -/
theorem displayedTailRep_core (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {Q : PacketRequest m n k b}
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b
      (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) ι)
    (E : ∀ i, PacketEvaluation (displayedCore F C γ scaleCoeff scaleRep)
      (A.test i))
    (i : ι) (sign : Bool) (j : Fin m) (hj : j.val ≠ 0) (α : Space j.val)
    (hagree : labelAgrees γ ⟨j.castSucc, α⟩)
    (z : ℂ) (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (hzD : z ∈ (E i).domain sign ⟨j.castSucc, α⟩) :
    ∃ s : CurrentRoom C sign j,
      s.lift = (E i).lift sign j ∧
      (A.test i).input z ∈ s.domain ∧
      ∀ word, ((E i).raw sign ⟨j.castSucc, α⟩).jet word z =
        complexIndependentJet word (s.monomialValue (tailExponent γ j))
          ((A.test i).input z) := by
  have e : (displayedCore F C γ scaleCoeff scaleRep).raw sign ⟨j.castSucc, α⟩ =
      displayedRaw F C γ scaleCoeff scaleRep sign ⟨j.castSucc, α⟩ := rfl
  have hband : labelBand ⟨j.castSucc, α⟩ (ne_of_lt j.isLt) = j := Fin.ext rfl
  have hraw' : (displayedCore F C γ scaleCoeff scaleRep).raw sign
      ⟨j.castSucc, α⟩ = bandMonomial C sign j (tailExponent γ j) := by
    rw [e, displayedRaw_of_tail F C γ scaleCoeff scaleRep sign ⟨j.castSucc, α⟩
      hj (ne_of_lt j.isLt) hagree, hband]
  obtain ⟨W_s, s_disp, _, hzWs, hsLift, hlocalS⟩ :=
    bandMonomial_local_coverage (E i) sign j (tailExponent γ j) z hz
  let s : CurrentRoom C sign j :=
    { lift := s_disp.lift
      logarithm := s_disp.logarithm
      background := s_disp.background
      logarithm_lift := s_disp.logarithm_lift
      background_lift := s_disp.background_lift }
  have hmemS : (A.test i).input z ∈ s.domain := hlocalS z ⟨hzWs, hz⟩
  have hsLift' : s.lift = (E i).lift sign j := hsLift
  have hsRaw : s.lift = ((E i).raw sign ⟨j.castSucc, α⟩).lift := by
    rw [hsLift', (E i).raw_lift sign j α]
  obtain ⟨W, r, _, hzW, htag, hlocal⟩ :=
    ((E i).raw sign ⟨j.castSucc, α⟩).locally_represented z hzD
  have hmemR : (A.test i).input z ∈
      ((displayedCore F C γ scaleCoeff scaleRep).raw sign
        ⟨j.castSucc, α⟩).domain r :=
    (hlocal z ⟨hzW, hzD⟩).1
  let r' : (bandMonomial C sign j (tailExponent γ j)).Representative :=
    cast (congrArg LiftedFunction.Representative hraw') r
  have hmemR' : (A.test i).input z ∈
      (bandMonomial C sign j (tailExponent γ j)).domain r' := by
    rw [← domain_cast_eq hraw' r]
    exact hmemR
  have htag' : (bandMonomial C sign j (tailExponent γ j)).tag r' =
      ((E i).raw sign ⟨j.castSucc, α⟩).lift := by
    rw [← tag_cast_eq hraw' r]
    exact htag
  refine ⟨s, hsLift', hmemS, ?_⟩
  intro word
  have hjet := (hlocal z ⟨hzW, hzD⟩).2 word
  have hfun : ((displayedCore F C γ scaleCoeff scaleRep).raw sign
      ⟨j.castSucc, α⟩).value r =
      (bandMonomial C sign j (tailExponent γ j)).value r' := by
    funext y
    exact raw_value_of_eq hraw' r y
  rw [hfun] at hjet
  have hagree_jet := Hilbert16.PacketCalculus.representative_jet_eq
    (bandMonomial C sign j (tailExponent γ j))
    ⟨r', hmemR', htag'⟩
    ⟨s, hmemS, hsRaw⟩
    word
  exact hjet.trans hagree_jet

/-- Every on-path band (`labelAgrees γ ⟨j.castSucc, α⟩`) satisfies the
`displayedMonomialJetConst γ Hin.Blog word` bound on its own band room. -/
theorem displayedOnPath_logConst (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {Q : PacketRequest m n k b}
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b
      (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) ι)
    (E : ∀ i, PacketEvaluation (displayedCore F C γ scaleCoeff scaleRep)
      (A.test i))
    {T_raw : RateThreshold m}
    (Hin : DisplayedMonomialInput F C γ scaleCoeff scaleRep R ι A E T_raw)
    (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (hagree : labelAgrees γ ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hw : word ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).derivatives)
    (z : ℂ) (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (hzD : z ∈ (E i).domain sign ⟨j.castSucc, α⟩)
    (hr : T_raw.Ready (A.test i).path z.re) :
    logPlusNorm (((E i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
      displayedMonomialJetConst γ Hin.Blog word := by
  have hwK : word.length ≤ Hin.K := Hin.scope_covers word hw
  by_cases hj : j.val = 0
  · have hjF : j = C.firstBand := Fin.ext (hj.trans C.firstBand_zero.symm)
    have hzF : z ∈ ((A.test i).geometry.room sign C.firstBand).domain := hjF ▸ hz
    obtain ⟨s, hsLift, hmemS, hjets⟩ :=
      displayedBandZeroRep_core F C γ scaleCoeff scaleRep R ι A E
        i sign j hj α z hz hzD
    rw [hjets word]
    exact displayedMonomial_logConst F C γ scaleCoeff scaleRep R ι A E
      Hin i sign C.firstBand γ word hwK s z hzF hmemS hsLift hr
  · obtain ⟨s, hsLift, hmemS, hjets⟩ :=
      displayedTailRep_core F C γ scaleCoeff scaleRep R ι A E
        i sign j hj α hagree z hz hzD
    rw [hjets word]
    exact le_trans
      (displayedMonomial_logConst F C γ scaleCoeff scaleRep R ι A E
        Hin i sign j (tailExponent γ j) word hwK s z hz hmemS hsLift hr)
      (displayedMonomialJetConst_tailExponent_le γ j Hin.Blog Hin.Blog_nonneg word)

/-- On-path monomial bound (`labelAgrees γ`): both band zero and positive
on-path bands use `displayedOnPath_logConst` plus `1 ≤ scale.re`.
Source: 04-calculus.tex:337–354. -/
theorem displayedMonomial_hmono (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {Q : PacketRequest m n k b}
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b
      (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) ι)
    (E : ∀ i, PacketEvaluation (displayedCore F C γ scaleCoeff scaleRep)
      (A.test i))
    {T_raw : RateThreshold m}
    (Hin : DisplayedMonomialInput F C γ scaleCoeff scaleRep R ι A E T_raw)
    (C0 : ℝ)
    (hC0 : ∀ w ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).derivatives,
      displayedMonomialJetConst γ Hin.Blog w ≤ C0)
    (hscale_ge : ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ ((A.test i).geometry.room sign j).domain →
      T_raw.Ready (A.test i).path z.re →
      1 ≤ (((A.test i).geometry.determination sign j).scale j z).re)
    (_hscale_nn : ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ ((A.test i).geometry.room sign j).domain →
      T_raw.Ready (A.test i).path z.re →
      0 ≤ (((A.test i).geometry.determination sign j).scale j z).re) :
    ∀ (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
      (_hagree : labelAgrees γ ⟨j.castSucc, α⟩),
    ∀ (word : List (ComplexDerivativeSlot (n + k))),
    word ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).derivatives →
    ∀ z : ℂ, z ∈ ((A.test i).geometry.room sign j).domain →
    z ∈ (E i).domain sign ⟨j.castSucc, α⟩ →
    T_raw.Ready (A.test i).path z.re →
    logPlusNorm (((E i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
      C0 * (((A.test i).geometry.determination sign j).scale j z).re +
        C0 * (A.test i).path.enteringExceptional j := by
  intro i sign j α hagree word hw z hz hzD hr
  have hC0nn : 0 ≤ C0 := le_trans
    (displayedMonomialJetConst_nonneg γ Hin.Blog Hin.Blog_nonneg word)
    (hC0 word hw)
  have hconst := displayedOnPath_logConst F C γ scaleCoeff scaleRep R ι A E
    Hin i sign j α hagree word hw z hz hzD hr
  have hge := hscale_ge i sign j z hz hr
  have h1 : logPlusNorm (((E i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
      C0 * (((A.test i).geometry.determination sign j).scale j z).re := by
    refine le_trans hconst (le_trans (hC0 word hw) ?_)
    calc C0 = C0 * 1 := (mul_one _).symm
      _ ≤ C0 * (((A.test i).geometry.determination sign j).scale j z).re :=
          mul_le_mul_of_nonneg_left hge hC0nn
  have h2 : 0 ≤ C0 * (A.test i).path.enteringExceptional j :=
    mul_nonneg hC0nn ((A.test i).path.enteringExceptional_nonnegative j)
  linarith

/-- Side version of the on-path monomial bound (exc-free). -/
theorem displayedMonomial_hmono_side (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {Q : PacketRequest m n k b}
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b
      (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) ι)
    (E : ∀ i, PacketEvaluation (displayedCore F C γ scaleCoeff scaleRep)
      (A.test i))
    {T_raw : RateThreshold m}
    (Hin : DisplayedMonomialInput F C γ scaleCoeff scaleRep R ι A E T_raw)
    (C0 : ℝ)
    (hC0 : ∀ w ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).derivatives,
      displayedMonomialJetConst γ Hin.Blog w ≤ C0)
    (hscale_ge : ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ ((A.test i).geometry.room sign j).domain →
      T_raw.Ready (A.test i).path z.re →
      1 ≤ (((A.test i).geometry.determination sign j).scale j z).re)
    (_hscale_nn : ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ ((A.test i).geometry.room sign j).domain →
      T_raw.Ready (A.test i).path z.re →
      0 ≤ (((A.test i).geometry.determination sign j).scale j z).re) :
    ∀ (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
      (_hagree : labelAgrees γ ⟨j.castSucc, α⟩),
    ∀ (word : List (ComplexDerivativeSlot (n + k))),
    word ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).derivatives →
    ∀ z : ℂ, z ∈ ((A.test i).geometry.room sign j).fringe →
    z ∈ (E i).domain sign ⟨j.castSucc, α⟩ →
    T_raw.Ready (A.test i).path z.re →
    logPlusNorm (((E i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
      C0 * (((A.test i).geometry.determination sign j).scale j z).re := by
  intro i sign j α hagree word hw z hz hzD hr
  have hC0nn : 0 ≤ C0 := le_trans
    (displayedMonomialJetConst_nonneg γ Hin.Blog Hin.Blog_nonneg word)
    (hC0 word hw)
  have hconst := displayedOnPath_logConst F C γ scaleCoeff scaleRep R ι A E
    Hin i sign j α hagree word hw z hz.1 hzD hr
  have hge := hscale_ge i sign j z hz.1 hr
  refine le_trans hconst (le_trans (hC0 word hw) ?_)
  calc C0 = C0 * 1 := (mul_one _).symm
    _ ≤ C0 * (((A.test i).geometry.determination sign j).scale j z).re :=
        mul_le_mul_of_nonneg_left hge hC0nn

/-- Nonnegativity of the current determination scale on every band room,
from reference-scale positivity and the retained buffer inequality.
Discharges the `scale_nn` field of `DisplayedEstimatesInput` unconditionally. -/
theorem displayedScale_nonneg (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {Q : PacketRequest m n k b}
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b
      (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) ι)
    {T_raw : RateThreshold m}
    (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (_ : T_raw.Ready (A.test i).path z.re) :
    0 ≤ (((A.test i).geometry.determination sign j).scale j z).re := by
  have href := (A.test i).geometry.reference_positive sign j j z.re hz.1
  have hpositive : 0 < (A.test i).path.scale j z.re /
      (1 + (A.test i).path.referenceLog j z.re) ^ (A.test i).geometry.bufferPower :=
    div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
  exact le_of_lt (hpositive.trans_le ((A.test i).geometry.retained_buffer sign j j z le_rfl hz))

/-- Elementary exponential dominance over any fixed polynomial power `(1 + x) ^ N`
once `x ≥ N + N^2 * (N + 1)`. -/
theorem one_add_pow_le_exp_of_ge (N : ℕ) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : (N : ℝ) + (N : ℝ) * (N : ℝ) * ((N : ℝ) + 1) ≤ x) :
    (1 + x) ^ N ≤ Real.exp x := by
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h1 : (1 + x) / ((N : ℝ) + 1) ≤ Real.exp ((1 + x) / ((N : ℝ) + 1)) :=
    le_trans (by linarith) (Real.add_one_le_exp ((1 + x) / ((N : ℝ) + 1)))
  have h2 : ((1 + x) / ((N : ℝ) + 1)) ^ N ≤
      Real.exp ((N : ℝ) * ((1 + x) / ((N : ℝ) + 1))) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) h1 N
  have h3 : ((N : ℝ) + 1) ^ N ≤ Real.exp ((N : ℝ) * (N : ℝ)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (N : ℝ)]) N
  have h4 : (1 + x) ^ N = ((1 + x) / ((N : ℝ) + 1)) ^ N * ((N : ℝ) + 1) ^ N := by
    rw [← mul_pow, div_mul_cancel₀ _ (ne_of_gt hN1)]
  rw [h4]
  refine le_trans (mul_le_mul h2 h3 (by positivity) (Real.exp_nonneg _)) ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hmul : ((N : ℝ) * ((1 + x) / ((N : ℝ) + 1)) + (N : ℝ) * (N : ℝ)) * ((N : ℝ) + 1) ≤
      x * ((N : ℝ) + 1) := by
    have h_eq : ((N : ℝ) * ((1 + x) / ((N : ℝ) + 1)) + (N : ℝ) * (N : ℝ)) * ((N : ℝ) + 1) =
        (N : ℝ) * (1 + x) + (N : ℝ) * (N : ℝ) * ((N : ℝ) + 1) := by
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ (ne_of_gt hN1)]
    linarith
  exact le_of_mul_le_mul_right hmul hN1

/-- Explicit logarithm threshold ensuring `1 ≤ P.scale j u / (1 + P.referenceLog j u) ^ N`
for every band `j : Fin m`. -/
def scaleThreshold (m : ℕ) (N : ℕ) : RateThreshold m :=
  ⟨List.ofFn (fun j : Fin m =>
    (RateExpression.logarithm j, (N : ℝ) + (N : ℝ) * (N : ℝ) * ((N : ℝ) + 1)))⟩

/-- Every comparison expression in `scaleThreshold m N` appears in `A.threshold`. -/
theorem scaleThreshold_expressions {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (N : ℕ) :
    ∀ e ∈ (scaleThreshold m N).comparisons,
      ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
  intro e he
  rcases List.mem_ofFn.mp he with ⟨j, rfl⟩
  obtain ⟨t, ht, hteq⟩ := A.logarithm_comparisons j
  exact ⟨t, ht, hteq.symm⟩

/-- Every comparison expression in `scaleThreshold m N` diverges along each test path. -/
theorem scaleThreshold_comparisons_diverge {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (N : ℕ) (i : ι) :
    ∀ e ∈ (scaleThreshold m N).comparisons,
      Filter.Tendsto (e.1.eval (A.test i).path) Filter.atTop Filter.atTop := by
  intro e he
  obtain ⟨t, ht, hteq⟩ := scaleThreshold_expressions A N e he
  rw [hteq]
  exact A.comparisons_diverge i t ht

/-- Once `scaleThreshold m N` is ready and `T.geometry.bufferPower ≤ N`, the real
part of the current determination scale is at least `1` on every band room. -/
theorem scale_ge_of_scaleThreshold {R : PacketRequest m n k b}
    (T : PacketTest F n b R) {N : ℕ} (hbuf : T.geometry.bufferPower ≤ N)
    (sign : Bool) (j : Fin m) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain)
    (hr : (scaleThreshold m N).Ready T.path z.re) :
    1 ≤ ((T.geometry.determination sign j).scale j z).re := by
  have href : 1 < T.path.referenceLog j z.re :=
    T.geometry.reference_positive sign j j z.re hz.1
  have hmem : (RateExpression.logarithm j, (N : ℝ) + (N : ℝ) * (N : ℝ) * ((N : ℝ) + 1)) ∈
      (scaleThreshold m N).comparisons :=
    List.mem_ofFn.mpr ⟨j, rfl⟩
  have hge : (N : ℝ) + (N : ℝ) * (N : ℝ) * ((N : ℝ) + 1) ≤ T.path.referenceLog j z.re :=
    hr _ hmem
  have hpow_le : (1 + T.path.referenceLog j z.re) ^ T.geometry.bufferPower ≤
      (1 + T.path.referenceLog j z.re) ^ N :=
    pow_le_pow_right₀ (by linarith) hbuf
  have hexp_le : (1 + T.path.referenceLog j z.re) ^ N ≤ T.path.scale j z.re :=
    one_add_pow_le_exp_of_ge N (by linarith) hge
  have hden_pos : 0 < (1 + T.path.referenceLog j z.re) ^ T.geometry.bufferPower :=
    pow_pos (by linarith) _
  have hdiv_ge : 1 ≤ T.path.scale j z.re /
      (1 + T.path.referenceLog j z.re) ^ T.geometry.bufferPower :=
    (one_le_div hden_pos).mpr (hpow_le.trans hexp_le)
  exact hdiv_ge.trans (T.geometry.retained_buffer sign j j z le_rfl hz)

/-- Every normalization request in the displayed working request is realized
on its owning band room by the lifted band-monomial formula evaluation.
Discharges the `normalization` field of `DisplayedEstimatesInput`
unconditionally. -/
def displayedNormalization (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {Q : PacketRequest m n k b}
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b
      (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) ι)
    (E : ∀ i, PacketEvaluation (displayedCore F C γ scaleCoeff scaleRep)
      (A.test i))
    (i : ι) (sign : Bool) (r : NormalizationRequest m)
    (_ : r ∈ ((displayedMergeRequest F C γ scaleCoeff scaleRep R Q)).normalizations) :
    FormulaEvaluation (E i) (PacketFormula.normalization sign r.band r.exponent)
      ((A.test i).geometry.room sign r.band).domain := by
  simpa only [neg_neg] using
    bandMonomialFormulaEvaluation (E i) sign r.band (fun l => -r.exponent l)

/-- A requested background atom is available at its actual point
of use, including a use on the preceding fringe.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,141–158. -/
theorem displayedBackgroundDomain (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {Q : PacketRequest m n k b}
    (R : PacketRequest m n k b)
    {T : PacketTest F n b (displayedMergeRequest F C γ scaleCoeff scaleRep R Q)}
    (E : PacketEvaluation (displayedCore F C γ scaleCoeff scaleRep) T)
    (sign : Bool) (j : Fin m) (α : Space j.val) (l : Fin m)
    {z : ℂ} (cover : T.CoverAt E.domain E.backgroundRawDomain z)
    (hd : T.BackgroundDemandAt (displayedMergeRequest F C γ scaleCoeff scaleRep R Q)
      l sign ⟨j.castSucc, α⟩ z) :
    z ∈ E.backgroundRawDomain l sign ⟨j.castSucc, α⟩ := by
  obtain ⟨v, hv, hs, hb, he, ho, hz⟩ := hd
  have h := cover.2 v hv l hb ho hz
  rw [hs, he] at h
  exact h

/-- Each atom is covered on its selected source region, with the
threshold of the actual family.
Source: 03-separation.tex:91–147,174–205 and 04-calculus.tex:95–127,407–415. -/
theorem displayedRequestedSourceDomain (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {Q : PacketRequest m n k b}
    (R : PacketRequest m n k b)
    {T : PacketTest F n b (displayedMergeRequest F C γ scaleCoeff scaleRep R Q)}
    (E : PacketEvaluation (displayedCore F C γ scaleCoeff scaleRep) T)
    (sign : Bool) (j : Fin m)
    (a : PacketAtom (displayedCore F C γ scaleCoeff scaleRep))
    (requested : RequestedSourceObject
      ((displayedMergeRequest F C γ scaleCoeff scaleRep R Q)) sign j a)
    {H : RateThreshold m}
    (cover : ∀ z : ℂ, T.InWindow H z.re → T.CoverAt E.domain E.backgroundRawDomain z) :
    T.sourceRegion H sign j a ⊆ a.domain E := by
  intro z hz
  have atPoint := cover z hz.1.2
  rcases requested with ⟨α, rfl, _⟩ | ⟨l, rfl⟩ | ⟨l, α, rfl, _⟩
  · exact atPoint.1 sign _ hz.2
  · exact hz.1.1.1
  · exact displayedBackgroundDomain F C γ scaleCoeff scaleRep R E sign j α l atPoint hz.2

open scoped Topology

/-- Pointwise anti-Cauchy-Riemann defect operator along a pair of directions `v_im, v_re`. -/
private noncomputable def crDefectAt {E_vec : Type*} [NormedAddCommGroup E_vec] [NormedSpace ℝ E_vec]
    (v_im v_re : E_vec) (f : E_vec → ℂ) (x : E_vec) : ℂ :=
  fderiv ℝ f x v_im - Complex.I * fderiv ℝ f x v_re

private theorem crDefectAt_congr {E_vec : Type*} [NormedAddCommGroup E_vec] [NormedSpace ℝ E_vec]
    {v_im v_re : E_vec} {f g : E_vec → ℂ} {x : E_vec} (h : f =ᶠ[𝓝 x] g) :
    crDefectAt v_im v_re f x = crDefectAt v_im v_re g x := by
  simp only [crDefectAt, h.fderiv_eq]

private theorem crDefectAt_const {E_vec : Type*} [NormedAddCommGroup E_vec] [NormedSpace ℝ E_vec]
    (v_im v_re : E_vec) (c : ℂ) (x : E_vec) :
    crDefectAt v_im v_re (fun _ => c) x = 0 := by
  simp [crDefectAt]

private theorem crDefectAt_add {E_vec : Type*} [NormedAddCommGroup E_vec] [NormedSpace ℝ E_vec]
    {v_im v_re : E_vec} {f g : E_vec → ℂ} {x : E_vec}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    crDefectAt v_im v_re (fun y => f y + g y) x =
      crDefectAt v_im v_re f x + crDefectAt v_im v_re g x := by
  have hfd : fderiv ℝ (fun y => f y + g y) x = fderiv ℝ f x + fderiv ℝ g x :=
    fderiv_add hf hg
  simp only [crDefectAt, hfd, add_apply]
  ring

private theorem crDefectAt_neg {E_vec : Type*} [NormedAddCommGroup E_vec] [NormedSpace ℝ E_vec]
    {v_im v_re : E_vec} {f : E_vec → ℂ} {x : E_vec} :
    crDefectAt v_im v_re (fun y => -f y) x = -crDefectAt v_im v_re f x := by
  simp only [crDefectAt, fderiv_fun_neg, neg_apply]
  ring

private theorem crDefectAt_mul {E_vec : Type*} [NormedAddCommGroup E_vec] [NormedSpace ℝ E_vec]
    {v_im v_re : E_vec} {f g : E_vec → ℂ} {x : E_vec}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    crDefectAt v_im v_re (fun y => f y * g y) x =
      crDefectAt v_im v_re f x * g x + f x * crDefectAt v_im v_re g x := by
  have hfd : fderiv ℝ (fun y => f y * g y) x =
      f x • fderiv ℝ g x + g x • fderiv ℝ f x :=
    fderiv_mul hf hg
  simp only [crDefectAt, hfd, add_apply, smul_apply, smul_eq_mul]
  ring

private theorem crDefectAt_cexp {E_vec : Type*} [NormedAddCommGroup E_vec] [NormedSpace ℝ E_vec]
    {v_im v_re : E_vec} {f : E_vec → ℂ} {x : E_vec}
    (hf : DifferentiableAt ℝ f x) :
    crDefectAt v_im v_re (fun y => Complex.exp (f y)) x =
      Complex.exp (f x) * crDefectAt v_im v_re f x := by
  have hfd : fderiv ℝ (fun y => Complex.exp (f y)) x =
      Complex.exp (f x) • fderiv ℝ f x :=
    hf.hasFDerivAt.cexp.fderiv
  simp only [crDefectAt, hfd, smul_apply, smul_eq_mul]
  ring

private theorem differentiableAt_list_sum_gen {E_vec : Type*}
    [NormedAddCommGroup E_vec] [NormedSpace ℝ E_vec]
    {α : Type*} (L : List α) (F_map : α → E_vec → ℂ) {x : E_vec}
    (hdiff : ∀ a ∈ L, DifferentiableAt ℝ (F_map a) x) :
    DifferentiableAt ℝ (fun y => (L.map (fun a => F_map a y)).sum) x := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hdiff hd List.mem_cons_self).add
      (ih (fun a ha => hdiff a (List.mem_cons_of_mem hd ha)))

private theorem differentiableAt_list_prod_gen {E_vec : Type*}
    [NormedAddCommGroup E_vec] [NormedSpace ℝ E_vec]
    {α : Type*} (L : List α) (F_map : α → E_vec → ℂ) {x : E_vec}
    (hdiff : ∀ a ∈ L, DifferentiableAt ℝ (F_map a) x) :
    DifferentiableAt ℝ (fun y => (L.map (fun a => F_map a y)).prod) x := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (hdiff hd List.mem_cons_self).mul
      (ih (fun a ha => hdiff a (List.mem_cons_of_mem hd ha)))

private theorem crDefectAt_list_sum {E_vec : Type*}
    [NormedAddCommGroup E_vec] [NormedSpace ℝ E_vec]
    {v_im v_re : E_vec} {α : Type*} (L : List α) (F_map : α → E_vec → ℂ) {x : E_vec}
    (hdiff : ∀ a ∈ L, DifferentiableAt ℝ (F_map a) x)
    (hzero : ∀ a ∈ L, crDefectAt v_im v_re (F_map a) x = 0) :
    crDefectAt v_im v_re (fun y => (L.map (fun a => F_map a y)).sum) x = 0 := by
  induction L with
  | nil => simpa [List.map_nil, List.sum_nil] using crDefectAt_const v_im v_re 0 x
  | cons hd tl ih =>
    have hhd : DifferentiableAt ℝ (F_map hd) x := hdiff hd List.mem_cons_self
    have htl : DifferentiableAt ℝ (fun y => (tl.map (fun a => F_map a y)).sum) x :=
      differentiableAt_list_sum_gen tl F_map (fun a ha => hdiff a (List.mem_cons_of_mem hd ha))
    simp only [List.map_cons, List.sum_cons]
    rw [crDefectAt_add hhd htl, hzero hd List.mem_cons_self,
      ih (fun a ha => hdiff a (List.mem_cons_of_mem hd ha))
         (fun a ha => hzero a (List.mem_cons_of_mem hd ha)),
      add_zero]

private theorem crDefectAt_list_prod {E_vec : Type*}
    [NormedAddCommGroup E_vec] [NormedSpace ℝ E_vec]
    {v_im v_re : E_vec} {α : Type*} (L : List α) (F_map : α → E_vec → ℂ) {x : E_vec}
    (hdiff : ∀ a ∈ L, DifferentiableAt ℝ (F_map a) x)
    (hzero : ∀ a ∈ L, crDefectAt v_im v_re (F_map a) x = 0) :
    crDefectAt v_im v_re (fun y => (L.map (fun a => F_map a y)).prod) x = 0 := by
  induction L with
  | nil => simpa [List.map_nil, List.prod_nil] using crDefectAt_const v_im v_re 1 x
  | cons hd tl ih =>
    have hhd : DifferentiableAt ℝ (F_map hd) x := hdiff hd List.mem_cons_self
    have htl : DifferentiableAt ℝ (fun y => (tl.map (fun a => F_map a y)).prod) x :=
      differentiableAt_list_prod_gen tl F_map (fun a ha => hdiff a (List.mem_cons_of_mem hd ha))
    simp only [List.map_cons, List.prod_cons]
    rw [crDefectAt_mul hhd htl, hzero hd List.mem_cons_self,
      ih (fun a ha => hdiff a (List.mem_cons_of_mem hd ha))
         (fun a ha => hzero a (List.mem_cons_of_mem hd ha)),
      zero_mul, mul_zero, add_zero]

private noncomputable def ambientJetDefect {d : ℕ}
    {E_vec : Type*} [NormedAddCommGroup E_vec] [NormedSpace ℝ E_vec]
    (v_im v_re : E_vec) (ι_in : E_vec → ComplexSpace d) (x₀ : E_vec)
    (g : ComplexSpace d → ℂ) (u : List (ComplexDerivativeSlot d)) : ℂ :=
  crDefectAt v_im v_re (fun x => complexIndependentJet u g (ι_in x)) x₀

private theorem ambientJetDefect_congr {d : ℕ}
    {E_vec : Type*} [NormedAddCommGroup E_vec] [NormedSpace ℝ E_vec]
    {v_im v_re : E_vec} {ι_in : E_vec → ComplexSpace d} {x₀ : E_vec}
    (hι : ContinuousAt ι_in x₀)
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hx₀ : ι_in x₀ ∈ U)
    {g₁ g₂ : ComplexSpace d → ℂ} (heq : Set.EqOn g₁ g₂ U)
    (u : List (ComplexDerivativeSlot d)) :
    ambientJetDefect v_im v_re ι_in x₀ g₁ u = ambientJetDefect v_im v_re ι_in x₀ g₂ u := by
  apply crDefectAt_congr
  filter_upwards [hι.preimage_mem_nhds (hU.mem_nhds hx₀)] with x hx
  have hloc : g₁ =ᶠ[𝓝 (ι_in x)] g₂ := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact heq hy
  exact (complexIndependentJet_eventuallyEq hloc u).self_of_nhds

private theorem ambientJetDefect_add_zero {d : ℕ}
    {E_vec : Type*} [NormedAddCommGroup E_vec] [NormedSpace ℝ E_vec]
    {v_im v_re : E_vec} {ι_in : E_vec → ComplexSpace d} {x₀ : E_vec}
    (hι : DifferentiableAt ℝ ι_in x₀)
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hx₀ : ι_in x₀ ∈ U)
    {g₁ g₂ : ComplexSpace d → ℂ}
    (hg₁ : ContDiffOn ℝ (⊤ : ℕ∞) g₁ U) (hg₂ : ContDiffOn ℝ (⊤ : ℕ∞) g₂ U)
    {u : List (ComplexDerivativeSlot d)}
    (h₁ : ambientJetDefect v_im v_re ι_in x₀ g₁ u = 0)
    (h₂ : ambientJetDefect v_im v_re ι_in x₀ g₂ u = 0) :
    ambientJetDefect v_im v_re ι_in x₀ (fun y => g₁ y + g₂ y) u = 0 := by
  have hcongr : (fun x => complexIndependentJet u (fun y => g₁ y + g₂ y) (ι_in x)) =ᶠ[𝓝 x₀]
      (fun x => complexIndependentJet u g₁ (ι_in x) + complexIndependentJet u g₂ (ι_in x)) := by
    filter_upwards [hι.continuousAt.preimage_mem_nhds (hU.mem_nhds hx₀)] with x hx
    exact independentJet_add hU hg₁ hg₂ u hx
  have hd₁ : DifferentiableAt ℝ (fun x => complexIndependentJet u g₁ (ι_in x)) x₀ :=
    (smooth_jets_differentiable g₁ U hU hg₁ u (ι_in x₀) hx₀).comp x₀ hι
  have hd₂ : DifferentiableAt ℝ (fun x => complexIndependentJet u g₂ (ι_in x)) x₀ :=
    (smooth_jets_differentiable g₂ U hU hg₂ u (ι_in x₀) hx₀).comp x₀ hι
  unfold ambientJetDefect at h₁ h₂ ⊢
  rw [crDefectAt_congr hcongr, crDefectAt_add hd₁ hd₂, h₁, h₂, add_zero]

private theorem ambientJetDefect_neg_zero {d : ℕ}
    {E_vec : Type*} [NormedAddCommGroup E_vec] [NormedSpace ℝ E_vec]
    {v_im v_re : E_vec} {ι_in : E_vec → ComplexSpace d} {x₀ : E_vec}
    (hι : ContinuousAt ι_in x₀)
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hx₀ : ι_in x₀ ∈ U)
    {g : ComplexSpace d → ℂ} (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    {u : List (ComplexDerivativeSlot d)}
    (h : ambientJetDefect v_im v_re ι_in x₀ g u = 0) :
    ambientJetDefect v_im v_re ι_in x₀ (fun y => -g y) u = 0 := by
  have hcongr : (fun x => complexIndependentJet u (fun y => -g y) (ι_in x)) =ᶠ[𝓝 x₀]
      (fun x => -complexIndependentJet u g (ι_in x)) := by
    filter_upwards [hι.preimage_mem_nhds (hU.mem_nhds hx₀)] with x hx
    exact independentJet_neg hU hg u hx
  unfold ambientJetDefect at h ⊢
  rw [crDefectAt_congr hcongr, crDefectAt_neg, h, neg_zero]

private theorem ambientJetDefect_const_mul_zero {d : ℕ}
    {E_vec : Type*} [NormedAddCommGroup E_vec] [NormedSpace ℝ E_vec]
    {v_im v_re : E_vec} {ι_in : E_vec → ComplexSpace d} {x₀ : E_vec}
    (hι : DifferentiableAt ℝ ι_in x₀)
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hx₀ : ι_in x₀ ∈ U)
    {g : ComplexSpace d → ℂ} (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) (c : ℂ)
    {u : List (ComplexDerivativeSlot d)}
    (h : ambientJetDefect v_im v_re ι_in x₀ g u = 0) :
    ambientJetDefect v_im v_re ι_in x₀ (fun y => c * g y) u = 0 := by
  have hcongr : (fun x => complexIndependentJet u (fun y => c * g y) (ι_in x)) =ᶠ[𝓝 x₀]
      (fun x => c * complexIndependentJet u g (ι_in x)) := by
    filter_upwards [hι.continuousAt.preimage_mem_nhds (hU.mem_nhds hx₀)] with x hx
    exact independentJet_const_mul hU hg c u hx
  have hd : DifferentiableAt ℝ (fun x => complexIndependentJet u g (ι_in x)) x₀ :=
    (smooth_jets_differentiable g U hU hg u (ι_in x₀) hx₀).comp x₀ hι
  unfold ambientJetDefect at h ⊢
  rw [crDefectAt_congr hcongr, crDefectAt_mul (differentiableAt_const c) hd,
    crDefectAt_const, zero_mul, h, mul_zero, add_zero]

private theorem ambientJetDefect_finset_sum_zero {d : ℕ}
    {E_vec : Type*} [NormedAddCommGroup E_vec] [NormedSpace ℝ E_vec]
    {v_im v_re : E_vec} {ι_in : E_vec → ComplexSpace d} {x₀ : E_vec}
    (hι : DifferentiableAt ℝ ι_in x₀)
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hx₀ : ι_in x₀ ∈ U)
    {α : Type*} (S : Finset α) (A_map : α → ComplexSpace d → ℂ)
    (hA : ∀ a ∈ S, ContDiffOn ℝ (⊤ : ℕ∞) (A_map a) U)
    {u : List (ComplexDerivativeSlot d)}
    (hzero : ∀ a ∈ S, ambientJetDefect v_im v_re ι_in x₀ (A_map a) u = 0) :
    ambientJetDefect v_im v_re ι_in x₀ (fun y => ∑ a ∈ S, A_map a y) u = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hcongr : (fun x => complexIndependentJet u (fun _ => (0 : ℂ)) (ι_in x)) =ᶠ[𝓝 x₀]
        (fun _ => (0 : ℂ)) :=
      Filter.Eventually.of_forall fun x => congrFun (independentJet_zero u) (ι_in x)
    simpa only [Finset.sum_empty, ambientJetDefect, crDefectAt_congr hcongr]
      using crDefectAt_const v_im v_re 0 x₀
  | @insert a s ha ih =>
    have hfun : Set.EqOn (fun y => ∑ b ∈ insert a s, A_map b y)
        (fun y => A_map a y + ∑ b ∈ s, A_map b y) U :=
      fun _ _ => Finset.sum_insert ha
    rw [ambientJetDefect_congr hι.continuousAt hU hx₀ hfun u]
    exact ambientJetDefect_add_zero hι hU hx₀
      (hA a (Finset.mem_insert_self a s))
      (ContDiffOn.sum fun b hb => hA b (Finset.mem_insert_of_mem hb))
      (hzero a (Finset.mem_insert_self a s))
      (ih (fun b hb => hA b (Finset.mem_insert_of_mem hb))
          (fun b hb => hzero b (Finset.mem_insert_of_mem hb)))

private theorem ambientJetDefect_cexp_zero {d : ℕ}
    {E_vec : Type*} [NormedAddCommGroup E_vec] [NormedSpace ℝ E_vec]
    {v_im v_re : E_vec} {ι_in : E_vec → ComplexSpace d} {x₀ : E_vec}
    (hι : DifferentiableAt ℝ ι_in x₀)
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hx₀ : ι_in x₀ ∈ U)
    {g : ComplexSpace d → ℂ} (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    {w : List (ComplexDerivativeSlot d)}
    (hzero : ∀ u, u.Sublist w → ambientJetDefect v_im v_re ι_in x₀ g u = 0) :
    ambientJetDefect v_im v_re ι_in x₀ (fun y => Complex.exp (g y)) w = 0 := by
  have hg_diff : ∀ u y, y ∈ U → DifferentiableAt ℝ (complexIndependentJet u g) y :=
    smooth_jets_differentiable g U hU hg
  have hcomp_diff : ∀ u, DifferentiableAt ℝ (fun x => complexIndependentJet u g (ι_in x)) x₀ :=
    fun u => (hg_diff u (ι_in x₀) hx₀).comp x₀ hι
  have hcongr : (fun x => complexIndependentJet w (fun y => Complex.exp (g y)) (ι_in x)) =ᶠ[𝓝 x₀]
      (fun x => (((expJetForm w).map fun p =>
        p.1 * ((p.2.map fun u => complexIndependentJet u g (ι_in x)).prod)).sum) *
        Complex.exp (complexIndependentJet [] g (ι_in x))) := by
    filter_upwards [hι.continuousAt.preimage_mem_nhds (hU.mem_nhds hx₀)] with x hx
    exact expJetForm_correct w g U hU hg_diff (ι_in x) hx
  have hprod_diff : ∀ p ∈ expJetForm w,
      DifferentiableAt ℝ (fun x => (p.2.map fun u => complexIndependentJet u g (ι_in x)).prod) x₀ :=
    fun p _ => differentiableAt_list_prod_gen p.2
      (fun u x => complexIndependentJet u g (ι_in x)) (fun u _ => hcomp_diff u)
  have hterm_diff : ∀ p ∈ expJetForm w,
      DifferentiableAt ℝ (fun x => p.1 * ((p.2.map fun u => complexIndependentJet u g (ι_in x)).prod)) x₀ :=
    fun p hp => (differentiableAt_const p.1).mul (hprod_diff p hp)
  have hsum_diff : DifferentiableAt ℝ (fun x => (((expJetForm w).map fun p =>
      p.1 * ((p.2.map fun u => complexIndependentJet u g (ι_in x)).prod)).sum)) x₀ :=
    differentiableAt_list_sum_gen (expJetForm w)
      (fun p x => p.1 * ((p.2.map fun u => complexIndependentJet u g (ι_in x)).prod)) hterm_diff
  have hexp_diff : DifferentiableAt ℝ (fun x => Complex.exp (complexIndependentJet [] g (ι_in x))) x₀ :=
    (hcomp_diff []).cexp
  have hsum_zero : crDefectAt v_im v_re (fun x => (((expJetForm w).map fun p =>
      p.1 * ((p.2.map fun u => complexIndependentJet u g (ι_in x)).prod)).sum)) x₀ = 0 := by
    refine crDefectAt_list_sum (expJetForm w)
      (fun p x => p.1 * ((p.2.map fun u => complexIndependentJet u g (ι_in x)).prod))
      hterm_diff fun p hp => ?_
    rw [crDefectAt_mul (differentiableAt_const p.1) (hprod_diff p hp),
      crDefectAt_const, zero_mul, zero_add]
    have hp_zero : crDefectAt v_im v_re
        (fun x => (p.2.map fun u => complexIndependentJet u g (ι_in x)).prod) x₀ = 0 :=
      crDefectAt_list_prod p.2 (fun u x => complexIndependentJet u g (ι_in x))
        (fun u _ => hcomp_diff u)
        (fun u hu => hzero u (expJetForm_mem_sublist w p hp u hu))
    rw [hp_zero, mul_zero]
  have hexp_zero : crDefectAt v_im v_re
      (fun x => Complex.exp (complexIndependentJet [] g (ι_in x))) x₀ = 0 := by
    have h0 : crDefectAt v_im v_re (fun x => complexIndependentJet [] g (ι_in x)) x₀ = 0 :=
      hzero [] (List.nil_sublist w)
    rw [crDefectAt_cexp (hcomp_diff []), h0, mul_zero]
  unfold ambientJetDefect
  rw [crDefectAt_congr hcongr, crDefectAt_mul hsum_diff hexp_diff,
    hsum_zero, hexp_zero, zero_mul, mul_zero, add_zero]

private theorem currentRoom_scales_ambientJetDefect_zero
    {C : PacketCore Tag F n b}
    {E_vec : Type*} [NormedAddCommGroup E_vec] [NormedSpace ℝ E_vec]
    {v_im v_re : E_vec} {ι_in : E_vec → ComplexSpace (n + k)} {x₀ : E_vec}
    (hι : DifferentiableAt ℝ ι_in x₀)
    {sign : Bool} {j : Fin m} (s : CurrentRoom C sign j) (hx₀ : ι_in x₀ ∈ s.domain)
    {w : List (ComplexDerivativeSlot (n + k))}
    (hfree_zero : ∀ (c : Fin k) (u : List (ComplexDerivativeSlot (n + k))),
      ambientJetDefect v_im v_re ι_in x₀ (fun y => y (Fin.natAdd n c)) u = 0)
    (hbg_zero : ∀ (l : Fin m) (u : List (ComplexDerivativeSlot (n + k))),
      u.Sublist w →
      ambientJetDefect v_im v_re ι_in x₀ ((C.background sign j l).value (s.background l)) u = 0) :
    ∀ (l : Fin m) (u : List (ComplexDerivativeSlot (n + k))),
      u.Sublist w →
      ambientJetDefect v_im v_re ι_in x₀ (s.scaleValue l) u = 0 := by
  classical
  have aux : ∀ (r : ℕ) (l : Fin m), m - l.val = r →
      ∀ u, u.Sublist w → ambientJetDefect v_im v_re ι_in x₀ (s.scaleValue l) u = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro l hlr u hu
      by_cases hfree : l ∈ Set.range F.freeNode
      · obtain ⟨c, rfl⟩ := hfree
        have heq : Set.EqOn (s.scaleValue (F.freeNode c)) (fun y => y (Fin.natAdd n c)) s.domain :=
          fun y hy => (s.flag_equations y hy).1 c
        rw [ambientJetDefect_congr hι.continuousAt s.domain_open hx₀ heq u]
        exact hfree_zero c u
      · refine ambientJetDefect_cexp_zero hι s.domain_open hx₀
          (((C.logarithm sign j l).smooth (s.logarithm l)).mono
            fun y hy => ((s.mem_domain y).mp hy).1 l)
          (fun v hv => ?_)
        have hvw : v.Sublist w := hv.trans hu
        have heq : Set.EqOn ((C.logarithm sign j l).value (s.logarithm l))
            (fun y => (∑ q ∈ Finset.univ.filter (l < ·),
              (F.coefficient l q : ℂ) * s.scaleValue q y) +
              (C.background sign j l).value (s.background l) y) s.domain := by
          intro y hy
          rw [(s.flag_equations y hy).2 l hfree]
          change ((∑ q, (F.coefficient l q : ℂ) * s.scaleValue q y) +
            (C.background sign j l).value (s.background l) y) = _
          rw [triangular_sum]
        rw [ambientJetDefect_congr hι.continuousAt s.domain_open hx₀ heq v]
        refine ambientJetDefect_add_zero hι s.domain_open hx₀
          (ContDiffOn.sum fun q _ => contDiffOn_const.mul (s.scale_smooth q))
          (((C.background sign j l).smooth (s.background l)).mono
            fun y hy => ((s.mem_domain y).mp hy).2 l)
          ?_ (hbg_zero l v hvw)
        refine ambientJetDefect_finset_sum_zero hι s.domain_open hx₀
          (Finset.univ.filter (l < ·))
          (fun q y => (F.coefficient l q : ℂ) * s.scaleValue q y)
          (fun q _ => contDiffOn_const.mul (s.scale_smooth q))
          (fun q hq => ?_)
        have hlq : l < q := (Finset.mem_filter.mp hq).2
        have hlt : m - q.val < r := by have := q.isLt; omega
        exact ambientJetDefect_const_mul_zero hι s.domain_open hx₀
          (s.scale_smooth q) (F.coefficient l q : ℂ) (ih _ hlt q rfl v hvw)
  intro l u hu
  exact aux (m - l.val) l rfl u hu

private theorem currentRoom_monomial_ambientJetDefect_zero
    {C : PacketCore Tag F n b}
    {E_vec : Type*} [NormedAddCommGroup E_vec] [NormedSpace ℝ E_vec]
    {v_im v_re : E_vec} {ι_in : E_vec → ComplexSpace (n + k)} {x₀ : E_vec}
    (hι : DifferentiableAt ℝ ι_in x₀)
    {sign : Bool} {j : Fin m} (s : CurrentRoom C sign j) (hx₀ : ι_in x₀ ∈ s.domain)
    (γ' : Space m) {w : List (ComplexDerivativeSlot (n + k))}
    (hfree_zero : ∀ (c : Fin k) (u : List (ComplexDerivativeSlot (n + k))),
      ambientJetDefect v_im v_re ι_in x₀ (fun y => y (Fin.natAdd n c)) u = 0)
    (hbg_zero : ∀ (l : Fin m) (u : List (ComplexDerivativeSlot (n + k))),
      u.Sublist w →
      ambientJetDefect v_im v_re ι_in x₀ ((C.background sign j l).value (s.background l)) u = 0) :
    ambientJetDefect v_im v_re ι_in x₀ (s.monomialValue γ') w = 0 := by
  have hscales := currentRoom_scales_ambientJetDefect_zero hι s hx₀ hfree_zero hbg_zero
  refine ambientJetDefect_cexp_zero hι s.domain_open hx₀
    (ContDiffOn.neg (ContDiffOn.sum fun l _ => contDiffOn_const.mul (s.scale_smooth l)))
    (fun u hu => ?_)
  refine ambientJetDefect_neg_zero hι.continuousAt s.domain_open hx₀
    (ContDiffOn.sum fun l _ => contDiffOn_const.mul (s.scale_smooth l)) ?_
  refine ambientJetDefect_finset_sum_zero hι s.domain_open hx₀
    Finset.univ (fun l y => (γ' l : ℂ) * s.scaleValue l y)
    (fun l _ => contDiffOn_const.mul (s.scale_smooth l))
    (fun l _ => ambientJetDefect_const_mul_zero hι s.domain_open hx₀
      (s.scale_smooth l) (γ' l : ℂ) (hscales l u hu))

/-- Every on-path positive-band raw label of `displayedCore` represents
`bandMonomial C sign j (tailExponent γ j)`, so by the triangular flag
equations and Faà di Bruno (`expJetForm_correct`), its independent and path
source defects vanish whenever the current-band background source defects
vanish on sublists of `word`. -/
theorem displayedTailRaw_sourceDefect_zero (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {Q : PacketRequest m n k b}
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b
      (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) ι)
    (E : ∀ i, PacketEvaluation (displayedCore F C γ scaleCoeff scaleRep)
      (A.test i))
    (i : ι) (sign : Bool) (j : Fin m) (hj : j.val ≠ 0) (α : Space j.val)
    (hagree : labelAgrees γ ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k))
    {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (hzD : z ∈ (E i).domain sign ⟨j.castSucc, α⟩)
    (hbg_zero : ∀ (l : Fin m) (u : List (ComplexDerivativeSlot (n + k))),
      u.Sublist word →
      liftedDefect ((E i).background sign j l) u direction z = 0) :
    liftedDefect ((E i).raw sign ⟨j.castSucc, α⟩) word direction z = 0 := by
  let T := A.test i
  have hinputAn : AnalyticAt ℂ T.input z :=
    PacketTest.input_analyticAt T (T.room_ordinary_range hz).1
      (T.geometry.path_domain sign j hz)
  have hinputDiff : DifferentiableAt ℝ T.input z :=
    hinputAn.differentiableAt.restrictScalars ℝ
  have hband : labelBand ⟨j.castSucc, α⟩ (ne_of_lt j.isLt) = j := Fin.ext rfl
  have hraw' : (displayedCore F C γ scaleCoeff scaleRep).raw sign ⟨j.castSucc, α⟩ =
      bandMonomial C sign j (tailExponent γ j) := by
    change displayedRaw F C γ scaleCoeff scaleRep sign ⟨j.castSucc, α⟩ = _
    rw [displayedRaw_of_tail F C γ scaleCoeff scaleRep sign ⟨j.castSucc, α⟩
      hj (ne_of_lt j.isLt) hagree, hband]
  obtain ⟨W_s, s_disp, _, hzWs, hsLift, hlocalS⟩ :=
    bandMonomial_local_coverage (E i) sign j (tailExponent γ j) z hz
  let s : CurrentRoom C sign j :=
    { lift := s_disp.lift
      logarithm := s_disp.logarithm
      background := s_disp.background
      logarithm_lift := s_disp.logarithm_lift
      background_lift := s_disp.background_lift }
  have hmemS : T.input z ∈ s.domain := hlocalS z ⟨hzWs, hz⟩
  have hsLift' : s.lift = (E i).lift sign j := hsLift
  have hsRaw : s.lift = ((E i).raw sign ⟨j.castSucc, α⟩).lift := by
    rw [hsLift', (E i).raw_lift sign j α]
  have hraw_jet_near : ∀ (v : List (ComplexDerivativeSlot (n + k))),
      ∀ w ∈ (E i).domain sign ⟨j.castSucc, α⟩, T.input w ∈ s.domain →
        ((E i).raw sign ⟨j.castSucc, α⟩).jet v w =
          complexIndependentJet v (s.monomialValue (tailExponent γ j)) (T.input w) := by
    intro v w hwD hw_in
    obtain ⟨W, r, _, hwW, htag, hlocal⟩ :=
      ((E i).raw sign ⟨j.castSucc, α⟩).locally_represented w hwD
    have hmemR : T.input w ∈
        ((displayedCore F C γ scaleCoeff scaleRep).raw sign ⟨j.castSucc, α⟩).domain r :=
      (hlocal w ⟨hwW, hwD⟩).1
    let r' : (bandMonomial C sign j (tailExponent γ j)).Representative :=
      cast (congrArg LiftedFunction.Representative hraw') r
    have hmemR' : T.input w ∈ (bandMonomial C sign j (tailExponent γ j)).domain r' := by
      rw [← domain_cast_eq hraw' r]
      exact hmemR
    have htag' : (bandMonomial C sign j (tailExponent γ j)).tag r' =
        ((E i).raw sign ⟨j.castSucc, α⟩).lift := by
      rw [← tag_cast_eq hraw' r]
      exact htag
    have hjet := (hlocal w ⟨hwW, hwD⟩).2 v
    have hfun : ((displayedCore F C γ scaleCoeff scaleRep).raw sign ⟨j.castSucc, α⟩).value r =
        (bandMonomial C sign j (tailExponent γ j)).value r' := by
      funext y
      exact raw_value_of_eq hraw' r y
    rw [hfun] at hjet
    exact hjet.trans (Hilbert16.PacketCalculus.representative_jet_eq
      (bandMonomial C sign j (tailExponent γ j))
      ⟨r', hmemR', htag'⟩ ⟨s, hw_in, hsRaw⟩ v)
  have hbg_jet_near : ∀ (l : Fin m) (v : List (ComplexDerivativeSlot (n + k))),
      ∀ w ∈ (T.geometry.room sign j).domain, T.input w ∈ s.domain →
        ((E i).background sign j l).jet v w =
          complexIndependentJet v ((C.background sign j l).value (s.background l)) (T.input w) := by
    intro l v w hw_dom hw_in
    have hmemB : T.input w ∈ (C.background sign j l).domain (s.background l) :=
      ((s.mem_domain _).mp hw_in).2 l
    have htagB : (C.background sign j l).tag (s.background l) =
        ((E i).background sign j l).lift :=
      (s.background_lift l).trans (hsLift'.trans ((E i).background_lift sign j l).symm)
    exact evaluation_jet_at_representative ((E i).background sign j l) hw_dom
      ⟨s.background l, hmemB, htagB⟩ v
  have hfree_holo : ∀ (c : Fin k),
      AnalyticOnNhd ℂ (fun y : ComplexSpace (n + k) => y (Fin.natAdd n c)) Set.univ :=
    fun c x _ => (ContinuousLinearMap.proj (Fin.natAdd n c) :
      ComplexSpace (n + k) →L[ℂ] ℂ).analyticAt x
  cases direction with
  | independent i₀ =>
    have hraw_eq : liftedDefect ((E i).raw sign ⟨j.castSucc, α⟩) word (.independent i₀) z =
        ambientJetDefect (Pi.single i₀ Complex.I) (Pi.single i₀ 1) id (T.input z)
          (s.monomialValue (tailExponent γ j)) word := by
      change ((E i).raw sign ⟨j.castSucc, α⟩).jet ((i₀, true) :: word) z -
          Complex.I * ((E i).raw sign ⟨j.castSucc, α⟩).jet ((i₀, false) :: word) z = _
      rw [hraw_jet_near ((i₀, true) :: word) z hzD hmemS,
        hraw_jet_near ((i₀, false) :: word) z hzD hmemS]
      rfl
    rw [hraw_eq]
    refine currentRoom_monomial_ambientJetDefect_zero differentiableAt_id s hmemS
      (tailExponent γ j) (fun c u => ?_) (fun l u hu => ?_)
    · exact analyticAt_inputDefect_zero
        (analyticOnNhd_complexIndependentJet isOpen_univ (hfree_holo c) u (T.input z)
          (Set.mem_univ _)) i₀
    · have hbg_eq : liftedDefect ((E i).background sign j l) u (.independent i₀) z =
          ambientJetDefect (Pi.single i₀ Complex.I) (Pi.single i₀ 1) id (T.input z)
            ((C.background sign j l).value (s.background l)) u := by
        change ((E i).background sign j l).jet ((i₀, true) :: u) z -
            Complex.I * ((E i).background sign j l).jet ((i₀, false) :: u) z = _
        rw [hbg_jet_near l ((i₀, true) :: u) z hz hmemS,
          hbg_jet_near l ((i₀, false) :: u) z hz hmemS]
        rfl
      exact hbg_eq.symm.trans (hbg_zero l u hu)
  | path =>
    have hraw_eq : liftedDefect ((E i).raw sign ⟨j.castSucc, α⟩) word .path z =
        ambientJetDefect Complex.I 1 T.input z
          (s.monomialValue (tailExponent γ j)) word := by
      apply crDefectAt_congr
      filter_upwards [((E i).domain_open sign ⟨j.castSucc, α⟩).mem_nhds hzD,
        hinputDiff.continuousAt.preimage_mem_nhds (s.domain_open.mem_nhds hmemS)]
        with w hw_dom hw_in
      exact hraw_jet_near word w hw_dom hw_in
    rw [hraw_eq]
    refine currentRoom_monomial_ambientJetDefect_zero hinputDiff s hmemS
      (tailExponent γ j) (fun c u => ?_) (fun l u hu => ?_)
    · exact analyticAt_pathDefect_zero
        ((analyticOnNhd_complexIndependentJet isOpen_univ (hfree_holo c) u (T.input z)
          (Set.mem_univ _)).comp hinputAn)
    · have hbg_eq : liftedDefect ((E i).background sign j l) u .path z =
          ambientJetDefect Complex.I 1 T.input z
            ((C.background sign j l).value (s.background l)) u := by
        apply crDefectAt_congr
        filter_upwards [(T.geometry.room sign j).isOpen_domain.mem_nhds hz,
          hinputDiff.continuousAt.preimage_mem_nhds (s.domain_open.mem_nhds hmemS)]
          with w hw_dom hw_in
        exact hbg_jet_near l u w hw_dom hw_in
      exact hbg_eq.symm.trans (hbg_zero l u hu)

/-- Extending an off-path prefix by any child coordinate stays off-path. -/
theorem child_not_labelAgrees {γ : Space m} {j : Fin m} {α : Space j.val}
    (h : ¬ labelAgrees γ ⟨j.castSucc, α⟩) (a : ℝ) :
    ¬ labelAgrees γ (PacketLabel.child j α a) := by
  intro hchild
  apply h
  intro i
  have hi := hchild i.castSucc
  simpa [PacketLabel.child, Fin.snoc_castSucc] using hi

/-- Explicit jet of the current-band scale `exp(log_{sign, j, j})` expressed
in terms of the evaluation jets `(E.logarithm sign j j).jet`. -/
def expScaleJet {R' : PacketRequest m n k b} {T : PacketTest F n b R'}
    {C' : PacketCore Tag F n b} (E : PacketEvaluation C' T)
    (sign : Bool) (j : Fin m) (u : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  (((expJetForm u).map fun p =>
    p.1 * ((p.2.map fun u' => (E.logarithm sign j j).jet u' z).prod)).sum) *
    Complex.exp ((E.logarithm sign j j).jet [] z)

/-- Explicit jet of the transition weight `exp(-c * exp(log_{sign, j, j}))`
expressed in terms of `expScaleJet`. -/
def transitionWeightJet {R' : PacketRequest m n k b} {T : PacketTest F n b R'}
    {C' : PacketCore Tag F n b} (E : PacketEvaluation C' T)
    (sign : Bool) (j : Fin m) (c : ℝ) (q₁ : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  (((expJetForm q₁).map fun p =>
    p.1 * ((p.2.map fun u => -(c : ℂ) * expScaleJet E sign j u z).prod)).sum) *
    Complex.exp (-(c : ℂ) * Complex.exp ((E.logarithm sign j j).jet [] z))

/-- Explicit independent jet of the truncated transition remainder formula at `z`,
expressed purely in terms of the evaluation jets of the parent raw, child raws,
and current-band logarithm. -/
def transitionRemainderJet {R' : PacketRequest m n k b} {T : PacketTest F n b R'}
    {C' : PacketCore Tag F n b} (E : PacketEvaluation C' T)
    (t : TransitionRequest m) (terms : Finset ℝ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  (E.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).jet word z -
    ∑ c ∈ terms,
      ((wordSplits word).map fun qp =>
        transitionWeightJet E t.sign t.band c qp.1 z *
          (E.raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet qp.2 z).sum

/-- The transition jet uses only the points of the owning fringe where
both the parent and every retained child are available.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,141–158,291–306. -/
def transitionFormulaEvaluationOn {R' : PacketRequest m n k b} {T : PacketTest F n b R'}
    {C' : PacketCore Tag F n b} (E : PacketEvaluation C' T)
    (t : TransitionRequest m) (terms : Finset ℝ)
    {D : Set ℂ} (hD : D ⊆ (T.geometry.room t.sign t.band).fringe)
    (hparent : D ⊆
      E.domain t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hchild : ∀ c ∈ terms, D ⊆
      E.domain t.sign (PacketLabel.child t.band t.prefixValues c)) :
    FormulaEvaluation E (PacketFormula.transition t.sign t.band t.prefixValues terms.toList)
      D := by
  classical
  let f : PacketFormula C' :=
    PacketFormula.transition t.sign t.band t.prefixValues terms.toList
  have atoms : ∀ a ∈ f.atoms,
      a = .raw t.sign ⟨t.band.castSucc, t.prefixValues⟩ ∨
        ∃ c ∈ terms,
          a = .logarithm t.sign t.band t.band ∨
            a = .raw t.sign (PacketLabel.child t.band t.prefixValues c) := by
    intro a ha
    simpa [f, PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
      PacketFormula.atoms, PacketFormula.mem_atoms_sum] using ha
  have domains : ∀ a ∈ f.atoms,
      D ⊆ a.domain E := by
    intro a ha
    rcases atoms a ha with rfl | ⟨c, hc, rfl | rfl⟩
    · exact hparent
    · exact fun _ hz => (hD hz).1
    · exact hchild c hc
  refine
    { atom_domains := domains
      jet := transitionRemainderJet E t terms
      local_formula := fun z hz => ?_ }
  let allAtoms : Finset (PacketAtom C') :=
    insert (.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩)
      (insert (.logarithm t.sign t.band t.band)
        (terms.image fun c => PacketAtom.raw t.sign (PacketLabel.child t.band t.prefixValues c)))
  have hmem_parent : PacketAtom.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩ ∈ allAtoms :=
    Finset.mem_insert_self _ _
  have hmem_log : PacketAtom.logarithm t.sign t.band t.band ∈ allAtoms :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hmem_child : ∀ c ∈ terms,
      PacketAtom.raw t.sign (PacketLabel.child t.band t.prefixValues c) ∈ allAtoms :=
    fun c hc => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc))
  have hmem_atoms : ∀ a ∈ f.atoms, a ∈ allAtoms := by
    intro a ha
    rcases atoms a ha with rfl | ⟨c, hc, rfl | rfl⟩
    · exact hmem_parent
    · exact hmem_log
    · exact hmem_child c hc
  have allDomains : ∀ a ∈ allAtoms,
      D ⊆ a.domain E := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hparent
    · rcases Finset.mem_insert.mp ha with rfl | ha
      · exact fun _ hz => (hD hz).1
      · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
        exact hchild c hc
  let r : ∀ a : allAtoms, RepresentativeAt a.val.function
      ((a.val.evaluation E).lift) (T.input z) :=
    fun a => Classical.choose ((a.val.evaluation E).sample_representative
      (allDomains a.val a.property hz))
  let W := ⋂ a : allAtoms, a.val.function.domain (r a).representative
  let v : PacketAtom C' → ComplexSpace (n + k) → ℂ :=
    fun a => if h : a ∈ allAtoms then
      a.function.value (r ⟨a, h⟩).representative else 0
  have hW : IsOpen W := isOpen_iInter_of_finite fun a =>
    a.val.function.domain_open (r a).representative
  have hzW : T.input z ∈ W :=
    Set.mem_iInter.mpr fun a => (r a).contains
  have hv_smooth : ∀ a (ha : a ∈ allAtoms), ContDiffOn ℝ (⊤ : ℕ∞) (v a) W := by
    intro a ha
    rw [show v a = a.function.value (r ⟨a, ha⟩).representative from dite_eq_left ha]
    exact (a.function.smooth (r ⟨a, ha⟩).representative).mono
      (fun x hx => Set.mem_iInter.mp hx ⟨a, ha⟩)
  have hv_diff : ∀ a (ha : a ∈ allAtoms) u y, y ∈ W →
      DifferentiableAt ℝ (complexIndependentJet u (v a)) y :=
    fun a ha u y hy => smooth_jets_differentiable (v a) W hW (hv_smooth a ha) u y hy
  have hv_jet : ∀ a (ha : a ∈ allAtoms) u,
      complexIndependentJet u (v a) (T.input z) = (a.evaluation E).jet u z := by
    intro a ha u
    rw [show v a = a.function.value (r ⟨a, ha⟩).representative from dite_eq_left ha]
    exact (evaluation_jet_at_representative (a.evaluation E) (allDomains a ha hz) (r ⟨a, ha⟩) u).symm
  let Jl : ComplexSpace (n + k) → ℂ := v (.logarithm t.sign t.band t.band)
  have hJl_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Jl W := hv_smooth _ hmem_log
  have hJl_diff : ∀ u y, y ∈ W → DifferentiableAt ℝ (complexIndependentJet u Jl) y :=
    hv_diff _ hmem_log
  have hexpJl_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Complex.exp (Jl y)) W := hJl_smooth.cexp
  have hexpJl_diff : ∀ u y, y ∈ W →
      DifferentiableAt ℝ (complexIndependentJet u (fun y => Complex.exp (Jl y))) y :=
    smooth_jets_differentiable _ W hW hexpJl_smooth
  have hh_smooth : ∀ c : ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => -(c : ℂ) * Complex.exp (Jl y)) W :=
    fun _ => contDiffOn_const.mul hexpJl_smooth
  have hh_diff : ∀ (c : ℝ) u y, y ∈ W →
      DifferentiableAt ℝ (complexIndependentJet u (fun y => -(c : ℂ) * Complex.exp (Jl y))) y :=
    fun c => smooth_jets_differentiable _ W hW (hh_smooth c)
  have hw_smooth : ∀ c : ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Complex.exp (-(c : ℂ) * Complex.exp (Jl y))) W :=
    fun c => (hh_smooth c).cexp
  have hw_diff : ∀ (c : ℝ) u y, y ∈ W →
      DifferentiableAt ℝ
        (complexIndependentJet u (fun y => Complex.exp (-(c : ℂ) * Complex.exp (Jl y)))) y :=
    fun c => smooth_jets_differentiable _ W hW (hw_smooth c)
  have hF_smooth : ∀ c ∈ terms, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => Complex.exp (-(c : ℂ) * Complex.exp (Jl y)) *
        v (.raw t.sign (PacketLabel.child t.band t.prefixValues c)) y) W :=
    fun c hc => (hw_smooth c).mul (hv_smooth _ (hmem_child c hc))
  have hF_diff : ∀ c ∈ terms, ∀ u y, y ∈ W →
      DifferentiableAt ℝ (complexIndependentJet u
        (fun y => Complex.exp (-(c : ℂ) * Complex.exp (Jl y)) *
          v (.raw t.sign (PacketLabel.child t.band t.prefixValues c)) y)) y :=
    fun c hc => smooth_jets_differentiable _ W hW (hF_smooth c hc)
  have hJl0 : Jl (T.input z) = (E.logarithm t.sign t.band t.band).jet [] z :=
    hv_jet (.logarithm t.sign t.band t.band) hmem_log []
  have hexpJl_jet : ∀ u,
      complexIndependentJet u (fun y => Complex.exp (Jl y)) (T.input z) =
        expScaleJet E t.sign t.band u z := by
    intro u
    rw [expJetForm_correct u Jl W hW hJl_diff (T.input z) hzW]
    unfold expScaleJet expJetEval
    rw [hJl0]
    congr 1
    apply list_sum_congr
    intro p _
    obtain ⟨k_coeff, us⟩ := p
    change k_coeff * ((us.map fun u' => complexIndependentJet u' Jl (T.input z)).prod) =
      k_coeff * ((us.map fun u' => (E.logarithm t.sign t.band t.band).jet u' z).prod)
    congr 1
    congr 1
    apply List.map_congr_left
    intro u' _
    exact hv_jet (.logarithm t.sign t.band t.band) hmem_log u'
  have hh_jet : ∀ (c : ℝ) u,
      complexIndependentJet u (fun y => -(c : ℂ) * Complex.exp (Jl y)) (T.input z) =
        -(c : ℂ) * expScaleJet E t.sign t.band u z := by
    intro c u
    rw [complexIndependentJet_const_mul u (-(c : ℂ)) (fun y => Complex.exp (Jl y))
      W hW (hh_diff c) hexpJl_diff (T.input z) hzW, hexpJl_jet u]
  have hw_jet : ∀ (c : ℝ) q₁,
      complexIndependentJet q₁ (fun y => Complex.exp (-(c : ℂ) * Complex.exp (Jl y))) (T.input z) =
        transitionWeightJet E t.sign t.band c q₁ z := by
    intro c q₁
    rw [expJetForm_correct q₁ (fun y => -(c : ℂ) * Complex.exp (Jl y))
      W hW (hh_diff c) (T.input z) hzW]
    unfold transitionWeightJet expJetEval
    rw [hJl0]
    congr 1
    apply list_sum_congr
    intro p _
    obtain ⟨k_coeff, us⟩ := p
    change k_coeff * ((us.map fun u' =>
        complexIndependentJet u' (fun y => -(c : ℂ) * Complex.exp (Jl y)) (T.input z)).prod) =
      k_coeff * ((us.map fun u' => -(c : ℂ) * expScaleJet E t.sign t.band u' z).prod)
    congr 1
    congr 1
    apply List.map_congr_left
    intro u' _
    exact hh_jet c u'
  have hF_jet : ∀ c ∈ terms, ∀ word,
      complexIndependentJet word
        (fun y => Complex.exp (-(c : ℂ) * Complex.exp (Jl y)) *
          v (.raw t.sign (PacketLabel.child t.band t.prefixValues c)) y) (T.input z) =
        ((wordSplits word).map fun qp =>
          transitionWeightJet E t.sign t.band c qp.1 z *
            (E.raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet qp.2 z).sum := by
    intro c hc word
    rw [complexIndependentJet_mul_all_explicit word
      (fun y => Complex.exp (-(c : ℂ) * Complex.exp (Jl y)))
      (v (.raw t.sign (PacketLabel.child t.band t.prefixValues c)))
      W hW (hw_diff c) (hv_diff _ (hmem_child c hc)) (T.input z) hzW]
    apply list_sum_congr
    intro qp _
    rw [hw_jet c qp.1, hv_jet (.raw t.sign (PacketLabel.child t.band t.prefixValues c))
      (hmem_child c hc) qp.2]
    rfl
  have hfeval : f.eval v = fun x =>
      v (.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩) x -
        ∑ c ∈ terms,
          Complex.exp (-(c : ℂ) * Complex.exp (Jl x)) *
            v (.raw t.sign (PacketLabel.child t.band t.prefixValues c)) x := by
    funext x
    rw [show f = PacketFormula.transition t.sign t.band t.prefixValues terms.toList from rfl,
      transition_eval_eq, Finset.sum_map_toList]
  refine ⟨W, v, hW, hzW, ?_, ?_, ?_⟩
  · intro a ha
    have ha' : a ∈ allAtoms := hmem_atoms a ha
    refine ⟨(r ⟨a, ha'⟩).representative, (r ⟨a, ha'⟩).same_lift,
      fun x hx => Set.mem_iInter.mp hx ⟨a, ha'⟩, ?_⟩
    intro x _
    exact congrFun (dite_eq_left ha') x
  · intro x _
    simp [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
      PacketFormula.RegularAt, PacketFormula.regular_sum]
  · intro word
    rw [hfeval, remainder_jet_expand (v (.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩))
      terms (fun c y => Complex.exp (-(c : ℂ) * Complex.exp (Jl y)) *
        v (.raw t.sign (PacketLabel.child t.band t.prefixValues c)) y)
      word W hW (hv_diff _ hmem_parent) hF_diff (T.input z) hzW]
    unfold transitionRemainderJet
    congr 1
    · exact (hv_jet (.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩) hmem_parent word).symm
    · exact Finset.sum_congr rfl (fun c hc => (hF_jet c hc word).symm)

/-- Canonical `FormulaEvaluation` of the truncated transition formula on the
fringe of `t.band`, whose `.jet` is `transitionRemainderJet E t terms`. -/
def transitionFormulaEvaluation {R' : PacketRequest m n k b} {T : PacketTest F n b R'}
    {C' : PacketCore Tag F n b} (E : PacketEvaluation C' T)
    (t : TransitionRequest m) (terms : Finset ℝ)
    (hparent : (T.geometry.room t.sign t.band).fringe ⊆
      E.domain t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hchild : ∀ c ∈ terms, (T.geometry.room t.sign t.band).fringe ⊆
      E.domain t.sign (PacketLabel.child t.band t.prefixValues c)) :
    FormulaEvaluation E (PacketFormula.transition t.sign t.band t.prefixValues terms.toList)
      (T.geometry.room t.sign t.band).fringe :=
  transitionFormulaEvaluationOn E t terms (Set.Subset.refl _) hparent hchild

/-- Every on-path band label (`labelAgrees γ ⟨j.castSucc, α⟩`) of `displayedCore`
evaluates to `(bandMonomialEvaluation E sign j (tailExponent γ j)).jet word z`
on its owning band room. -/
theorem displayedOnPathRaw_jet_eq_bandMonomial (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R' : PacketRequest m n k b} {T : PacketTest F n b R'}
    (E : PacketEvaluation (displayedCore F C γ scaleCoeff scaleRep) T)
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (hagree : labelAgrees γ ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hzD : z ∈ E.domain sign ⟨j.castSucc, α⟩)
    (hz : z ∈ (T.geometry.room sign j).domain) :
    (E.raw sign ⟨j.castSucc, α⟩).jet word z =
      (bandMonomialEvaluation E sign j (tailExponent γ j)).jet word z := by
  obtain ⟨W_s, s_disp, _, hzWs, hsLift, hlocalS⟩ :=
    bandMonomial_local_coverage E sign j (tailExponent γ j) z hz
  have hmemS_disp : T.input z ∈ s_disp.domain := hlocalS z ⟨hzWs, hz⟩
  have hbm_jet : (bandMonomialEvaluation E sign j (tailExponent γ j)).jet word z =
      complexIndependentJet word (s_disp.monomialValue (tailExponent γ j)) (T.input z) :=
    evaluation_jet_at_representative (bandMonomialEvaluation E sign j (tailExponent γ j)) hz
      ⟨s_disp, hmemS_disp, hsLift⟩ word
  let s : CurrentRoom C sign j :=
    { lift := s_disp.lift
      logarithm := s_disp.logarithm
      background := s_disp.background
      logarithm_lift := s_disp.logarithm_lift
      background_lift := s_disp.background_lift }
  have hmemS : T.input z ∈ s.domain := hmemS_disp
  have hsRaw : s.lift = (E.raw sign ⟨j.castSucc, α⟩).lift :=
    hsLift.trans (E.raw_lift sign j α).symm
  obtain ⟨W, r, _, hzW, htag, hlocal⟩ :=
    (E.raw sign ⟨j.castSucc, α⟩).locally_represented z hzD
  have hmemR : T.input z ∈
      ((displayedCore F C γ scaleCoeff scaleRep).raw sign ⟨j.castSucc, α⟩).domain r :=
    (hlocal z ⟨hzW, hzD⟩).1
  have hjet := (hlocal z ⟨hzW, hzD⟩).2 word
  by_cases hj : j.val = 0
  · have hjF : j = C.firstBand := Fin.ext (hj.trans C.firstBand_zero.symm)
    subst hjF
    have htail : tailExponent γ C.firstBand = γ := tailExponent_root γ C.firstBand C.firstBand_zero
    have hraw' : (displayedCore F C γ scaleCoeff scaleRep).raw sign ⟨C.firstBand.castSucc, α⟩ =
        symmetricMonomial C γ :=
      displayedRaw_band_root F C γ scaleCoeff scaleRep sign C.firstBand α C.firstBand_zero
    let r' : (symmetricMonomial C γ).Representative :=
      cast (congrArg LiftedFunction.Representative hraw') r
    have hmemR' : T.input z ∈ (symmetricMonomial C γ).domain r' := by
      rw [← domain_cast_eq hraw' r]
      exact hmemR
    have htag' : (symmetricMonomial C γ).tag r' =
        (E.raw sign ⟨C.firstBand.castSucc, α⟩).lift := by
      rw [← tag_cast_eq hraw' r]
      exact htag
    have hfun : ((displayedCore F C γ scaleCoeff scaleRep).raw sign ⟨C.firstBand.castSucc, α⟩).value r =
        (symmetricMonomial C γ).value r' := by
      funext y
      exact raw_value_of_eq hraw' r y
    rw [hfun] at hjet
    have hagree_jet := Hilbert16.PacketCalculus.representative_jet_eq
      (symmetricMonomial C γ)
      ⟨r', hmemR', htag'⟩
      ⟨⟨sign, s⟩, hmemS, hsRaw⟩
      word
    rw [hbm_jet, htail]
    exact hjet.trans hagree_jet
  · have hband : labelBand ⟨j.castSucc, α⟩ (ne_of_lt j.isLt) = j := Fin.ext rfl
    have hraw' : (displayedCore F C γ scaleCoeff scaleRep).raw sign ⟨j.castSucc, α⟩ =
        bandMonomial C sign j (tailExponent γ j) := by
      change displayedRaw F C γ scaleCoeff scaleRep sign ⟨j.castSucc, α⟩ = _
      rw [displayedRaw_of_tail F C γ scaleCoeff scaleRep sign ⟨j.castSucc, α⟩
        hj (ne_of_lt j.isLt) hagree, hband]
    let r' : (bandMonomial C sign j (tailExponent γ j)).Representative :=
      cast (congrArg LiftedFunction.Representative hraw') r
    have hmemR' : T.input z ∈ (bandMonomial C sign j (tailExponent γ j)).domain r' := by
      rw [← domain_cast_eq hraw' r]
      exact hmemR
    have htag' : (bandMonomial C sign j (tailExponent γ j)).tag r' =
        (E.raw sign ⟨j.castSucc, α⟩).lift := by
      rw [← tag_cast_eq hraw' r]
      exact htag
    have hfun : ((displayedCore F C γ scaleCoeff scaleRep).raw sign ⟨j.castSucc, α⟩).value r =
        (bandMonomial C sign j (tailExponent γ j)).value r' := by
      funext y
      exact raw_value_of_eq hraw' r y
    rw [hfun] at hjet
    have hagree_jet := Hilbert16.PacketCalculus.representative_jet_eq
      (bandMonomial C sign j (tailExponent γ j))
      ⟨r', hmemR', htag'⟩
      ⟨s, hmemS, hsRaw⟩
      word
    rw [hbm_jet]
    exact hjet.trans hagree_jet

/-- Extending any prefix by `c ≠ γ j` leaves the `γ`-path. -/
theorem child_not_labelAgrees_of_ne {γ : Space m} {j : Fin m} {α : Space j.val}
    {c : ℝ} (hc : c ≠ γ j) :
    ¬ labelAgrees γ (PacketLabel.child j α c) := by
  intro hag
  apply hc
  simpa [PacketLabel.child, Fin.snoc_last] using hag (Fin.last j.val)

/-- Extending an on-path prefix by `γ j` stays on the `γ`-path. -/
theorem child_labelAgrees_self {γ : Space m} {j : Fin m} {α : Space j.val}
    (hagree : labelAgrees γ ⟨j.castSucc, α⟩) :
    labelAgrees γ (PacketLabel.child j α (γ j)) := by
  intro i
  refine Fin.lastCases ?_ ?_ i
  · simp [PacketLabel.child, Fin.snoc_last]
  · intro i'
    simpa [PacketLabel.child, Fin.snoc_castSucc] using hagree i'

/-- For `h : j.val + 1 < m`, `S.laterMonomialValue j γ` is identical to
`S.monomialValue (tailExponent γ ⟨j.val + 1, h⟩)`. -/
theorem laterMonomialValue_eq_succ {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}
    (S : CurrentRoom C sign band) (γ : Space m) (j : Fin m) (h : j.val + 1 < m)
    (x : ComplexSpace (n + k)) :
    S.laterMonomialValue j γ x =
      S.monomialValue (tailExponent γ ⟨j.val + 1, h⟩) x := by
  classical
  rw [CurrentRoom.laterMonomialValue, CurrentRoom.monomialValue]
  congr 1
  congr 1
  have hmem : ∀ i : Fin m, i ∈ Finset.univ.filter (fun i => j < i) ↔ j < i := by
    intro i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun i => j < i)) hmem
    (fun i => (γ i : ℂ) * S.scaleValue i x), Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hiff : j < i ↔ ¬ i < (⟨j.val + 1, h⟩ : Fin m) := by
    simp only [Fin.lt_def]
    omega
  by_cases hij : j < i
  · have hni : ¬ i < (⟨j.val + 1, h⟩ : Fin m) := hiff.mp hij
    simp [tailExponent, CurrentRoom.scaleValue, hij, hni]
  · have hi : i < (⟨j.val + 1, h⟩ : Fin m) := Classical.not_not.mp (mt hiff.mpr hij)
    simp [tailExponent, hij, hi]

/-- For `hm : j.val + 1 = m`, there are no strictly later indices after `j`,
so `S.laterMonomialValue j γ x = 1`. -/
theorem laterMonomialValue_eq_one_of_last {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}
    (S : CurrentRoom C sign band) (γ : Space m) (j : Fin m) (hm : j.val + 1 = m)
    (x : ComplexSpace (n + k)) :
    S.laterMonomialValue j γ x = 1 := by
  rw [CurrentRoom.laterMonomialValue]
  have hempty : ∀ i : LaterRate j, False := by
    intro ⟨i, hi⟩
    have := i.isLt
    have : j.val < i.val := hi
    omega
  have hsum : (∑ i : LaterRate j, (γ i.val : ℂ) * S.scaleValue i.val x) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact (hempty i).elim
  rw [hsum, neg_zero, Complex.exp_zero]

/-- For `hm : j.val + 1 = m`, the tail monomial starting at `j` is just the
single scale factor `exp(-γ_j Z_j)`. -/
theorem tailMonomial_eq_scale_of_last {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}
    (S : CurrentRoom C sign band) (γ : Space m) (j : Fin m) (hm : j.val + 1 = m)
    (x : ComplexSpace (n + k)) :
    S.monomialValue (tailExponent γ j) x =
      Complex.exp (-(γ j : ℂ) * S.scaleValue j x) := by
  rw [tailMonomial_extract S γ j x, laterMonomialValue_eq_one_of_last S γ j hm x, mul_one]

/-- For any `room : CurrentRoom C' sign band` representing the band room at `z`,
the independent jet of `y ↦ exp(-c * room.scaleValue band y)` at `T.input z`
equals `transitionWeightJet E sign band c word z`. -/
theorem transitionWeightJet_eq_complexIndependentJet
    {C' : PacketCore Tag F n b} {R' : PacketRequest m n k b} {T : PacketTest F n b R'}
    (E : PacketEvaluation C' T) (sign : Bool) (band : Fin m) (c : ℝ)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ (T.geometry.room sign band).domain)
    (room : CurrentRoom C' sign band)
    (hroom : T.input z ∈ room.domain)
    (htag : room.lift = E.lift sign band) :
    complexIndependentJet word
        (fun y => Complex.exp (-(c : ℂ) * room.scaleValue band y)) (T.input z) =
      transitionWeightJet E sign band c word z := by
  let rL := room.logarithm band
  let W := (C'.logarithm sign band band).domain rL
  let Jl := (C'.logarithm sign band band).value rL
  have hW : IsOpen W := (C'.logarithm sign band band).domain_open rL
  have hzW : T.input z ∈ W := ((room.mem_domain (T.input z)).mp hroom).1 band
  have hLtag : (C'.logarithm sign band band).tag rL = (E.logarithm sign band band).lift :=
    (room.logarithm_lift band).trans (htag.trans (E.logarithm_lift sign band band).symm)
  have hJl_jet : ∀ u, complexIndependentJet u Jl (T.input z) =
      (E.logarithm sign band band).jet u z :=
    fun u => (evaluation_jet_at_representative (E.logarithm sign band band) hz ⟨rL, hzW, hLtag⟩ u).symm
  have hJl0 : Jl (T.input z) = (E.logarithm sign band band).jet [] z := hJl_jet []
  have hJl_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Jl W := (C'.logarithm sign band band).smooth rL
  have hJl_diff : ∀ u y, y ∈ W → DifferentiableAt ℝ (complexIndependentJet u Jl) y :=
    smooth_jets_differentiable Jl W hW hJl_smooth
  have hexpJl_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Complex.exp (Jl y)) W := hJl_smooth.cexp
  have hexpJl_diff : ∀ u y, y ∈ W →
      DifferentiableAt ℝ (complexIndependentJet u (fun y => Complex.exp (Jl y))) y :=
    smooth_jets_differentiable _ W hW hexpJl_smooth
  have hh_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => -(c : ℂ) * Complex.exp (Jl y)) W :=
    contDiffOn_const.mul hexpJl_smooth
  have hh_diff : ∀ u y, y ∈ W →
      DifferentiableAt ℝ (complexIndependentJet u (fun y => -(c : ℂ) * Complex.exp (Jl y))) y :=
    smooth_jets_differentiable _ W hW hh_smooth
  have hexpJl_jet : ∀ u,
      complexIndependentJet u (fun y => Complex.exp (Jl y)) (T.input z) =
        expScaleJet E sign band u z := by
    intro u
    rw [expJetForm_correct u Jl W hW hJl_diff (T.input z) hzW]
    unfold expScaleJet expJetEval
    rw [hJl0]
    congr 1
    apply list_sum_congr
    intro p _
    obtain ⟨k_coeff, us⟩ := p
    change k_coeff * ((us.map fun u' => complexIndependentJet u' Jl (T.input z)).prod) =
      k_coeff * ((us.map fun u' => (E.logarithm sign band band).jet u' z).prod)
    congr 1
    congr 1
    apply List.map_congr_left
    intro u' _
    exact hJl_jet u'
  have hh_jet : ∀ u,
      complexIndependentJet u (fun y => -(c : ℂ) * Complex.exp (Jl y)) (T.input z) =
        -(c : ℂ) * expScaleJet E sign band u z := by
    intro u
    rw [complexIndependentJet_const_mul u (-(c : ℂ)) (fun y => Complex.exp (Jl y))
      W hW hh_diff hexpJl_diff (T.input z) hzW, hexpJl_jet u]
  change complexIndependentJet word (fun y => Complex.exp (-(c : ℂ) * Complex.exp (Jl y))) (T.input z) =
    transitionWeightJet E sign band c word z
  rw [expJetForm_correct word (fun y => -(c : ℂ) * Complex.exp (Jl y))
    W hW hh_diff (T.input z) hzW]
  unfold transitionWeightJet expJetEval
  rw [hJl0]
  congr 1
  apply list_sum_congr
  intro p _
  obtain ⟨k_coeff, us⟩ := p
  change k_coeff * ((us.map fun u' =>
      complexIndependentJet u' (fun y => -(c : ℂ) * Complex.exp (Jl y)) (T.input z)).prod) =
    k_coeff * ((us.map fun u' => -(c : ℂ) * expScaleJet E sign band u' z).prod)
  congr 1
  congr 1
  apply List.map_congr_left
  intro u' _
  exact hh_jet u'

/-- At the last band `hm : band.val + 1 = m`, the `bandMonomialEvaluation` of
`tailExponent γ band` has the exact same jets as `transitionWeightJet E sign band (γ band)`. -/
theorem bandMonomialEvaluation_jet_eq_transitionWeightJet_of_last
    {C' : PacketCore Tag F n b} {R' : PacketRequest m n k b} {T : PacketTest F n b R'}
    (E : PacketEvaluation C' T) (γ : Space m) (sign : Bool) (band : Fin m)
    (hm : band.val + 1 = m)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ (T.geometry.room sign band).domain) :
    (bandMonomialEvaluation E sign band (tailExponent γ band)).jet word z =
      transitionWeightJet E sign band (γ band) word z := by
  obtain ⟨W, room, _, hWz, htag, hcoverage⟩ :=
    bandMonomial_local_coverage E sign band (tailExponent γ band) z hz
  have hroom : T.input z ∈ room.domain := hcoverage z ⟨hWz, hz⟩
  have hjet : (bandMonomialEvaluation E sign band (tailExponent γ band)).jet word z =
      complexIndependentJet word (room.monomialValue (tailExponent γ band)) (T.input z) :=
    evaluation_jet_at_representative (bandMonomialEvaluation E sign band (tailExponent γ band)) hz
      ⟨room, hroom, htag⟩ word
  have hfun : room.monomialValue (tailExponent γ band) =
      fun y => Complex.exp (-(γ band : ℂ) * room.scaleValue band y) :=
    funext (tailMonomial_eq_scale_of_last room γ band hm)
  rw [hjet, hfun]
  exact transitionWeightJet_eq_complexIndependentJet E sign band (γ band) word hz room hroom htag

/-- At the last band `hm : j.val + 1 = m`, `LaterRate j` is empty, so
`laterMonomialExponent` has zero array and `bandCorrectionUnit` is supported
only at `0`. -/
theorem bandCorrectionUnit_support_of_last (F : FlagSignature m k) (γ : Space m) (j : Fin m)
    (hm : j.val + 1 = m)
    (scaleCoeff : LaterRate j → ComplexOrdinaryGerm b)
    (backgroundDifference : LaterRate j → LocalIncrement j b)
    (ν : Retest.FlagExponent m)
    (hν : (bandCorrectionUnit F γ j scaleCoeff backgroundDifference).coeff ν ≠ 0) :
    ν = 0 := by
  let diff := monomialRateDifference F j scaleCoeff backgroundDifference
  change (laterMonomialUnit γ diff).coeff ν ≠ 0 at hν
  rw [laterMonomialUnit_exponential] at hν
  have hmem := formalExponential_support (laterMonomialExponent γ diff).array _ hν
  have hempty : ∀ i : LaterRate j, False := by
    intro ⟨i, hi⟩
    have := i.isLt
    have : j.val < i.val := hi
    omega
  have hsupp : Function.support (laterMonomialExponent γ diff).array.coeff = ∅ := by
    ext μ
    simp only [Function.mem_support, Set.mem_empty_iff_false, iff_false, Classical.not_not]
    change (∑ i : LaterRate j, ((diff i).scale _).array).coeff μ = 0
    rw [Retest.CoefficientArray.coeff_sum]
    apply Finset.sum_eq_zero
    intro i _
    exact (hempty i).elim
  rw [hsupp, AddSubmonoid.closure_empty] at hmem
  exact hmem

theorem positiveAt_add_lt {μ₁ μ₂ : Retest.FlagExponent m}
    (h₁ : μ₁ = 0 ∨ ∃ j₁ : Fin m, j₁.val + 1 < m ∧ PositiveAt j₁ μ₁)
    (h₂ : μ₂ = 0 ∨ ∃ j₂ : Fin m, j₂.val + 1 < m ∧ PositiveAt j₂ μ₂) :
    μ₁ + μ₂ = 0 ∨ ∃ j₀ : Fin m, j₀.val + 1 < m ∧ PositiveAt j₀ (μ₁ + μ₂) := by
  rcases h₁ with rfl | ⟨j₁, hj₁, hp₁⟩
  · simpa only [zero_add] using h₂
  · rcases h₂ with rfl | ⟨j₂, hj₂, hp₂⟩
    · exact Or.inr ⟨j₁, hj₁, by simpa only [add_zero] using hp₁⟩
    · rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · have hz₂ : ZeroThrough j₁ μ₂ := fun i hi => hp₂.1 i (lt_of_le_of_lt hi hlt)
        exact Or.inr ⟨j₁, hj₁, by rw [add_comm]; exact hz₂.add_positiveAt hp₁⟩
      · exact Or.inr ⟨j₁, hj₁, hp₁.add hp₂⟩
      · have hz₁ : ZeroThrough j₂ μ₁ := fun i hi => hp₁.1 i (lt_of_le_of_lt hi hgt)
        exact Or.inr ⟨j₂, hj₂, hz₁.add_positiveAt hp₂⟩

/-- Every supported exponent of `bandProductTree` is either `0` or `PositiveAt j₀`
for some non-last band `j₀` (`j₀.val + 1 < m`). -/
theorem bandProductTree_support_lt_last (F : FlagSignature m k) (γ : Space m)
    (scaleCoeff : (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (backgroundDifference : (j : Fin m) → LaterRate j → LocalIncrement j b)
    (sign : Bool) (ν : Retest.FlagExponent m)
    (hν : ((bandProductTree F γ scaleCoeff backgroundDifference).array sign).coeff ν ≠ 0) :
    ν = 0 ∨ ∃ j₀ : Fin m, j₀.val + 1 < m ∧ PositiveAt j₀ ν := by
  rw [bandProductTree_array] at hν
  suffices hmain : ∀ (js : List (Fin m)) (acc : Retest.CoefficientArray m (ComplexOrdinaryGerm b)),
      (∀ μ, acc.coeff μ ≠ 0 → μ = 0 ∨ ∃ j₀ : Fin m, j₀.val + 1 < m ∧ PositiveAt j₀ μ) →
      ∀ μ, (js.foldl (fun acc j =>
        acc * bandCorrectionUnit F γ j (scaleCoeff j) (backgroundDifference j)) acc).coeff μ ≠ 0 →
        μ = 0 ∨ ∃ j₀ : Fin m, j₀.val + 1 < m ∧ PositiveAt j₀ μ by
    refine hmain (List.finRange m) 1 (fun μ hμ => ?_) ν hν
    by_cases h0 : μ = 0
    · exact Or.inl h0
    · exact (hμ (by simp [Retest.CoefficientArray.coeff_one, h0])).elim
  intro js
  induction js with
  | nil =>
    intro acc hacc μ hμ
    exact hacc μ hμ
  | cons j js ih =>
    intro acc hacc μ hμ
    simp only [List.foldl] at hμ
    refine ih (acc * bandCorrectionUnit F γ j (scaleCoeff j) (backgroundDifference j)) ?_ μ hμ
    intro ξ hξ
    obtain ⟨μ₁, hμ₁, μ₂, hμ₂, hsum⟩ :=
      Retest.CoefficientArray.support_mul_subset acc
        (bandCorrectionUnit F γ j (scaleCoeff j) (backgroundDifference j))
        (Function.mem_support.mpr hξ)
    have hsum' : μ₁ + μ₂ = ξ := hsum
    rw [← hsum']
    refine positiveAt_add_lt (hacc μ₁ (Function.mem_support.mp hμ₁)) ?_
    by_cases hj : j.val + 1 < m
    · rcases laterMonomialUnit_support γ
        (monomialRateDifference F j (scaleCoeff j) (backgroundDifference j))
        μ₂ (Function.mem_support.mp hμ₂) with rfl | hp
      · exact Or.inl rfl
      · exact Or.inr ⟨j, hj, hp⟩
    · have hm : j.val + 1 = m := by
        have := j.isLt
        omega
      exact Or.inl (bandCorrectionUnit_support_of_last F γ j hm
        (scaleCoeff j) (backgroundDifference j) μ₂ (Function.mem_support.mp hμ₂))

theorem complexOrdinaryGerm_one_ne_zero : (1 : ComplexOrdinaryGerm b) ≠ 0 := by
  intro h
  have h10 : ((fun _ : Space n => (1 : ℂ)) : Filter.Germ (nhds b) ℂ) =
      ((fun _ : Space n => (0 : ℂ)) : Filter.Germ (nhds b) ℂ) :=
    congrArg Subtype.val h
  exact one_ne_zero ((Filter.Germ.coe_eq.mp h10).self_of_nhds)

theorem exponentialOrdinary_zero_value (a : Retest.CoefficientArray m (ComplexOrdinaryGerm b))
    (hpos : ∀ g, a.coeff g ≠ 0 → 0 < g)
    (A : ∀ g, OrdinaryCoefficient n b (a.coeff g))
    (x : ComplexSpace n) :
    (exponentialOrdinary a hpos A 0).value x = 1 := by
  classical
  have hc0 : (formalExponential a hpos).coeff 0 ≠ 0 := by
    rw [formalExponential_constant]
    exact complexOrdinaryGerm_one_ne_zero
  simp only [exponentialOrdinary, ordinaryVanish, hc0, ite_false,
    exponentialTaylorSum, ordinaryCoefficientRewrite, ordinaryCoefficientSum]
  let s := (Retest.finite_taylorCoefficientFiber
      (Retest.PrefixLeftFinite.of_finite (Set.finite_singleton (0 : Retest.FlagExponent m)))
      a.prefixLeftFinite hpos 0).toFinset
  have hs : s = {(0, [])} := by
    ext p
    simp only [s, Set.Finite.mem_toFinset,
      zero_raw_taylor_fiber (B := Function.support a.coeff) hpos,
      Set.mem_singleton_iff, Finset.mem_singleton]
  rw [Finset.sum_coe_sort (s := s) (f := fun p => (taylorWeightOrdinary a A p).value x), hs,
    Finset.sum_singleton]
  simp [taylorWeightOrdinary, ordinaryCoefficientMul, exponentialWeightOrdinary,
    ordinaryConstant, ordinaryListProd, ordinaryCoefficientRewrite, ordinaryOne]

theorem seriesProductOrdinary_zero_value (a c : Retest.CoefficientArray m (ComplexOrdinaryGerm b))
    (ha : ∀ ν : Retest.FlagExponent m, ν < 0 → a.coeff ν = 0)
    (hc : ∀ ν : Retest.FlagExponent m, ν < 0 → c.coeff ν = 0)
    (ha0 : a.coeff 0 = 1) (hc0 : c.coeff 0 = 1)
    (A : ∀ ν, OrdinaryCoefficient n b (a.coeff ν))
    (C : ∀ ν, OrdinaryCoefficient n b (c.coeff ν))
    (x : ComplexSpace n)
    (hA0 : (A 0).value x = 1) (hC0 : (C 0).value x = 1) :
    (seriesProductOrdinary a c A C 0).value x = 1 := by
  classical
  simp only [seriesProductOrdinary, ordinaryCoefficientRewrite, ordinaryCoefficientSum]
  let s := Finset.antidiagonal a.toHahnSeries.isPWO_support c.toHahnSeries.isPWO_support 0
  have hs : s = {(0, 0)} := by
    ext ⟨p₁, p₂⟩
    simp only [s, Finset.mem_antidiagonal,
      HahnSeries.mem_support, Retest.CoefficientArray.toHahnSeries, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hp₁, hp₂, hsum⟩
      have h₁ : 0 ≤ p₁ := support_nonneg ha (Function.mem_support.mpr hp₁)
      have h₂ : 0 ≤ p₂ := support_nonneg hc (Function.mem_support.mpr hp₂)
      have hp₁0 : p₁ = 0 := le_antisymm (by
        have : p₁ ≤ p₁ + p₂ := le_add_of_nonneg_right h₂
        simpa [hsum] using this) h₁
      have hp₂0 : p₂ = 0 := by simpa [hp₁0] using hsum
      exact ⟨hp₁0, hp₂0⟩
    · rintro ⟨rfl, rfl⟩
      refine ⟨?_, ?_, add_zero 0⟩
      · rw [ha0]
        exact complexOrdinaryGerm_one_ne_zero
      · rw [hc0]
        exact complexOrdinaryGerm_one_ne_zero
  rw [Finset.sum_coe_sort (s := s)
    (f := fun p => (ordinaryCoefficientMul (A p.1) (C p.2)).value x),
    hs, Finset.sum_singleton]
  simp [ordinaryCoefficientMul, hA0, hC0]

theorem indexedProductOrdinary_zero_value
    (acc : Retest.CoefficientArray m (ComplexOrdinaryGerm b))
    (hacc : ∀ ν : Retest.FlagExponent m, ν < 0 → acc.coeff ν = 0)
    (hacc0 : acc.coeff 0 = 1)
    (A : ∀ ν, OrdinaryCoefficient n b (acc.coeff ν))
    (factor : Fin m → Retest.CoefficientArray m (ComplexOrdinaryGerm b))
    (hfac : ∀ j ν, ν < 0 → (factor j).coeff ν = 0)
    (hfac0 : ∀ j, (factor j).coeff 0 = 1)
    (R : ∀ j ν, OrdinaryCoefficient n b ((factor j).coeff ν))
    (js : List (Fin m)) (x : ComplexSpace n)
    (hA0 : (A 0).value x = 1)
    (hR0 : ∀ j, (R j 0).value x = 1) :
    (indexedProductOrdinary acc A factor R js 0).value x = 1 := by
  induction js generalizing acc A with
  | nil => exact hA0
  | cons j js ih =>
    simp only [indexedProductOrdinary]
    exact ih (acc * factor j)
      (fun ν hν => mul_coeff_nonnegative acc (factor j) hacc (hfac j) hν)
      (mul_unit_constant acc (factor j) hacc (hfac j) hacc0 (hfac0 j))
      (fun μ => seriesProductOrdinary acc (factor j) A (R j) μ)
      (seriesProductOrdinary_zero_value acc (factor j) hacc (hfac j) hacc0 (hfac0 j)
        A (R j) x hA0 (hR0 j))

theorem castLeaf_child_self_of_last {γ : Space m} {j : Fin m} (hm : j.val + 1 = m)
    {α : Space j.val} (hagree : labelAgrees γ ⟨j.castSucc, α⟩) :
    castLeaf (PacketLabel.child j α (γ j)) hm = γ := by
  funext i
  by_cases hi : i.val < j.val
  · have hpref := congrFun (castLeaf_child_prefix j α (γ j) hm) ⟨i.val, hi⟩
    simpa [PacketLabel.takePrefix] using hpref.trans (hagree ⟨i.val, hi⟩)
  · have hij : i = j := by
      apply Fin.ext
      have := i.isLt
      omega
    subst hij
    exact castLeaf_child i α (γ i) hm

#print axioms Hilbert16.ExponentialMonomial.displayedScale_nonneg
#print axioms Hilbert16.ExponentialMonomial.one_add_pow_le_exp_of_ge
#print axioms Hilbert16.ExponentialMonomial.scaleThreshold_expressions
#print axioms Hilbert16.ExponentialMonomial.scaleThreshold_comparisons_diverge
#print axioms Hilbert16.ExponentialMonomial.scale_ge_of_scaleThreshold
#print axioms Hilbert16.ExponentialMonomial.displayedNormalization
#print axioms Hilbert16.ExponentialMonomial.displayedRequestedSourceDomain
#print axioms Hilbert16.ExponentialMonomial.displayedTailRaw_sourceDefect_zero
#print axioms Hilbert16.ExponentialMonomial.child_not_labelAgrees
#print axioms Hilbert16.ExponentialMonomial.transitionFormulaEvaluation
#print axioms Hilbert16.ExponentialMonomial.displayedOnPathRaw_jet_eq_bandMonomial
#print axioms Hilbert16.ExponentialMonomial.child_not_labelAgrees_of_ne
#print axioms Hilbert16.ExponentialMonomial.child_labelAgrees_self
#print axioms Hilbert16.ExponentialMonomial.laterMonomialValue_eq_succ
#print axioms Hilbert16.ExponentialMonomial.laterMonomialValue_eq_one_of_last
#print axioms Hilbert16.ExponentialMonomial.tailMonomial_eq_scale_of_last
#print axioms Hilbert16.ExponentialMonomial.transitionWeightJet_eq_complexIndependentJet
#print axioms Hilbert16.ExponentialMonomial.bandMonomialEvaluation_jet_eq_transitionWeightJet_of_last
#print axioms Hilbert16.ExponentialMonomial.bandProductTree_support_lt_last

end Hilbert16.ExponentialMonomial

