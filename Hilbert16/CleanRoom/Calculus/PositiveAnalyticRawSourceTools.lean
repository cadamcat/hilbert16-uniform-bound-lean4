import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.SmoothJetNorm
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RawTaylorRepresentatives
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.TupleJetBounds
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCoefBounds
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticJetBounds
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputColumns
import Hilbert16.Retest.PrefixSupport
/-! # Tools for the sources of the output raws

A supported source restricted to a set by its indicator is a supported source with the same
mechanism, cost and constants. A requested main label of the output asks, through the source
request, every member prefix it reads. Finitely many analytic functions composed with a tuple whose
value lies in a closed ball inside their domain and whose jets are bounded have jets bounded by one
constant; in particular the derivatives of the operation along the members' zero-prefix tuple obey
the coefficient bound of the defect identity wherever that tuple is controlled.
Source: `03-separation.tex:174–205`, `04-calculus.tex:101–127,245–285,288–306,632–647`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Metric Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open Hilbert16.AnalyticOperations.ArgumentTaylor
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

/-! ## Restriction of a source -/

section Restrict

variable {Rq : PacketRequest m n k b} {T : PacketTest F n b Rq} {C' : PacketCore Tag F n b}
  {E' : PacketEvaluation C' T} {sign : Bool} {j : Fin m} {Hth : RateThreshold m}

/-- A supported source restricted to a set: its value off the set is zero. -/
def restrictSource (src : PacketSource E' sign j Hth) (U : Set ℂ) : PacketSource E' sign j Hth where
  mechanism := src.mechanism
  value := U.indicator src.value
  support := fun _ hz => src.support (fun h => hz (Set.indicator_apply_eq_zero.mpr fun _ => h))
  cost := src.cost
  costLower := src.costLower
  costLower_positive := src.costLower_positive
  cost_comparison := fun z hz hr hv =>
    src.cost_comparison z hz hr (fun h => hv (Set.indicator_apply_eq_zero.mpr fun _ => h))
  cost_positive := fun z hz hr hv =>
    src.cost_positive z hz hr (fun h => hv (Set.indicator_apply_eq_zero.mpr fun _ => h))
  prefactor := src.prefactor
  prefactor_positive := src.prefactor_positive
  precision := src.precision
  precision_positive := src.precision_positive
  estimate := fun z hz hr => (norm_indicator_le_norm_self _ _).trans (src.estimate z hz hr)

theorem restrictSource_value_ne {src : PacketSource E' sign j Hth} {U : Set ℂ} {z : ℂ}
    (hz : (restrictSource src U).value z ≠ 0) : z ∈ U ∧ src.value z ≠ 0 :=
  Set.indicator_apply_ne_zero.mp hz

theorem restrictSource_value_of_mem (src : PacketSource E' sign j Hth) {U : Set ℂ} {z : ℂ}
    (hz : z ∈ U) : (restrictSource src U).value z = src.value z :=
  Set.indicator_of_mem hz _

end Restrict

/-! ## The members' requested prefixes -/

section Requested

variable {R O : PacketRequest m n k b} (hsrc : (sourceRequest A R).Refines O)

include hsrc in
/-- A requested main label of the output asks every member prefix it reads. -/
theorem requestedMainLabel_source {sign : Bool} {d : Fin (m + 1)} {α : Space d.val}
    (hα : R.RequestedMainLabel sign ⟨d, α⟩) {β : Space d.val}
    (hβ : β ∈ sourcePrefixes A sign d α) : O.RequestedMainLabel sign ⟨d, β⟩ := by
  classical
  rcases hα with hl | ⟨v, hv, hb, hs, hlab, hown⟩
  · left
    apply hsrc.1
    show _ ∈ R.labels ∪ sourceLabels A R
    refine Finset.mem_union_right _ ?_
    unfold sourceLabels
    exact Finset.mem_biUnion.mpr ⟨_, hl, Finset.mem_image.mpr ⟨β, hβ, rfl⟩⟩
  · right
    rcases v with ⟨vs, vl, vb, vo, vr⟩
    change vb = none at hb
    change vs = sign at hs
    change vl = ⟨d, α⟩ at hlab
    subst hb hlab hs
    have hmem : (⟨vs, ⟨d, β⟩, none, vo, vr⟩ : PacketDomainUse m) ∈
        (sourceRequest A R).domainUses := by
      show _ ∈ R.domainUses ++ sourceDomainUses A R.domainUses
      refine List.mem_append_right _ ?_
      unfold sourceDomainUses
      exact List.mem_flatMap.mpr ⟨_, hv, List.mem_map.mpr ⟨β, Finset.mem_toList.mpr hβ, rfl⟩⟩
    exact ⟨_, hsrc.2.2.2.1 _ hmem, rfl, rfl, rfl, hown⟩

include hsrc in
/-- The member raw of a prefix read by a requested output raw is a requested source object. -/
theorem requestedSourceObject_member {C' : PacketCore Tag F n b} {sign : Bool} {j : Fin m}
    {α : Space j.val} (hα : R.RequestedMainLabel sign ⟨j.castSucc, α⟩) {β : Space j.castSucc.val}
    (hβ : β ∈ sourcePrefixes A sign j.castSucc α) :
    RequestedSourceObject (C := C') O sign j (.raw sign ⟨j.castSucc, β⟩) :=
  Or.inl ⟨β, rfl, requestedMainLabel_source hsrc hα hβ⟩

end Requested

/-! ## Jets of finitely many analytic functions along a tuple -/

/-- **Jets of finitely many analytic functions along a bounded tuple.** For each order and each
bound `M` of the tuple's independent jets of positive length, finitely many functions analytic on
an open set have, along every tuple whose value lies in a closed ball inside it, independent jets
bounded by one constant. -/
theorem exists_family_jet_bound {U : Set (ComplexSpace s)} (hU : IsOpen U) {X : Type} [Fintype X]
    (f : X → ComplexSpace s → ℂ) (hf : ∀ x, AnalyticOnNhd ℂ (f x) U) {y₀ : ComplexSpace s}
    {ρ : ℝ} (ball : closedBall y₀ ρ ⊆ U) (r d : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (g : ComplexSpace d → ComplexSpace s) (V : Set (ComplexSpace d))
      (x : ComplexSpace d), IsOpen V → x ∈ V → (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x i) V) →
      MapsTo g V U → g x ∈ closedBall y₀ ρ →
      (∀ i (w : List (ComplexDerivativeSlot d)), 1 ≤ w.length → w.length ≤ r →
        ‖complexIndependentJet w (fun x => g x i) x‖ ≤ M) →
      ∀ c : X, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
        ‖complexIndependentJet w (fun x => f c (g x)) x‖ ≤ K := by
  classical
  have hbound : ∀ c : X, ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ r,
      ∀ z ∈ closedBall y₀ ρ, ‖iteratedFDeriv ℝ i (f c) z‖ ≤ C := fun c =>
    exists_iteratedFDeriv_bound hU (hf c) ball r
  choose C hC0 hC using hbound
  let Cmax : ℝ := ∑ c, C c
  have hCmax : ∀ c, C c ≤ Cmax := fun c =>
    Finset.single_le_sum (f := C) (fun c _ => hC0 c) (Finset.mem_univ c)
  have hCmax0 : 0 ≤ Cmax := Finset.sum_nonneg fun c _ => hC0 c
  let D : ℝ := max 1 (2 * (d : ℝ)) * max 1 M
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  refine ⟨(r.factorial : ℝ) * Cmax * D ^ r, by positivity, ?_⟩
  intro g V x hV hx hg hgU hgx hjets c w hw
  have hgs : ContDiffOn ℝ (⊤ : ℕ∞) g V := contDiffOn_pi.mpr hg
  have hhs : ContDiffOn ℝ (⊤ : ℕ∞) (f c) U :=
    AnalyticOnNhd.contDiffOn_of_completeSpace (AnalyticOnNhd.restrictScalars (𝕜 := ℝ) (hf c))
  have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) (f c ∘ g) V := hhs.comp hgs hgU
  refine (Hilbert16.AdditiveA.complexIndependentJet_norm_le_iteratedFDeriv hV hcomp hx w).trans ?_
  have hCi : ∀ i ≤ w.length, ‖iteratedFDerivWithin ℝ i (f c) U (g x)‖ ≤ Cmax := by
    intro i hi
    rw [iteratedFDerivWithin_of_isOpen i hU (hgU hx)]
    exact (hC c i (hi.trans hw) (g x) hgx).trans (hCmax c)
  have hDi : ∀ i, 1 ≤ i → i ≤ w.length → ‖iteratedFDerivWithin ℝ i g V x‖ ≤ D ^ i := by
    intro i hi1 hi
    rw [iteratedFDerivWithin_of_isOpen i hV hx]
    have htuple := norm_iteratedFDeriv_tuple_le_coordinate_jets hV hgs hx i hM
      (fun j color => hjets j (List.ofFn color) (by simpa using hi1)
        (by simpa using hi.trans hw))
    refine htuple.trans ?_
    calc (2 * (d : ℝ)) ^ i * M ≤ (max 1 (2 * (d : ℝ))) ^ i * (max 1 M) ^ i :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) (le_max_right _ _) i)
            ((le_max_right 1 M).trans (le_self_pow₀ (le_max_left _ _) (by omega))) hM
            (by positivity)
      _ = D ^ i := (mul_pow _ _ _).symm
  have hfdb := norm_iteratedFDerivWithin_comp_le hhs hgs (by exact_mod_cast le_top)
    hU.uniqueDiffOn hV.uniqueDiffOn hgU hx hCi hDi
  rw [iteratedFDerivWithin_of_isOpen w.length hV hx] at hfdb
  refine hfdb.trans ?_
  have hfac : (w.length.factorial : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_le hw
  have hpow : D ^ w.length ≤ D ^ r := pow_le_pow_right₀ hD1 hw
  calc (w.length.factorial : ℝ) * Cmax * D ^ w.length ≤ (r.factorial : ℝ) * Cmax * D ^ r := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hfac hCmax0) hpow (by positivity)
          (by positivity)

/-- **The coefficient bound of the defect identity from the zero-prefix control.** For a closed
ball inside the domain of the operation, an order and a bound of the zero prefixes' jets of
positive length, one constant bounds the normalized derivatives of the operation, with and without
one more coordinate, along every tuple with the members' zero-prefix jets at a point where the
zero-prefix tuple lies in the ball. -/
theorem exists_coeffJetBound (H : RegularOperation A B) {y₀ : ComplexSpace s} {ρ : ℝ}
    (ball : closedBall y₀ ρ ⊆ H.domain) (sign : Bool) (d : Fin (m + 1)) (α : Space d.val)
    (r : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Rq : PacketRequest m n k b} {T : PacketTest F n b Rq}
      (members : ∀ i, PacketEvaluation (A.core i) T) (z : ℂ),
      (fun i => ((members i).raw sign ⟨d, 0⟩).jet [] z) ∈ closedBall y₀ ρ →
      (∀ i (w : List (ComplexDerivativeSlot (n + k))), 1 ≤ w.length → w.length ≤ r →
        ‖((members i).raw sign ⟨d, 0⟩).jet w z‖ ≤ M) →
      CoeffJetBound H members sign d α z r K := by
  classical
  let f : (CompletedPrefixTaylorIndex A sign d α ⊕ (CompletedPrefixTaylorIndex A sign d α × Fin s)) →
      ComplexSpace s → ℂ :=
    Sum.elim
      (fun p y => (1 / (p.1.val.length.factorial : ℂ)) *
        analyticCoordinateJet (List.ofFn p.2.val) H.value y)
      (fun pi y => (1 / (pi.1.1.val.length.factorial : ℂ)) *
        analyticCoordinateJet [pi.2] (analyticCoordinateJet (List.ofFn pi.1.2.val) H.value) y)
  have hf : ∀ x, AnalyticOnNhd ℂ (f x) H.domain := by
    rintro (p | ⟨p, i⟩)
    · exact fun z hz => analyticAt_const.mul
        (analyticCoordinateJet_on (List.ofFn p.2.val) H.analytic z hz)
    · have hin : AnalyticOnNhd ℂ (analyticCoordinateJet (List.ofFn p.2.val) H.value) H.domain :=
        fun z hz => analyticCoordinateJet_on (List.ofFn p.2.val) H.analytic z hz
      exact fun z hz => analyticAt_const.mul (analyticCoordinateJet_on [i] hin z hz)
  obtain ⟨K, hK0, hK⟩ := exists_family_jet_bound H.domain_open f hf ball r (n + k) hM
  refine ⟨K, hK0, ?_⟩
  intro Rq T members z hball hbase y V hV hx hy hyU hjet p v hv
  have hyx : y (T.input z) = fun i => ((members i).raw sign ⟨d, 0⟩).jet [] z :=
    funext fun i => hjet i []
  have hyb : y (T.input z) ∈ closedBall y₀ ρ := by rw [hyx]; exact hball
  have hjets : ∀ i (w : List (ComplexDerivativeSlot (n + k))), 1 ≤ w.length → w.length ≤ r →
      ‖complexIndependentJet w (fun x => y x i) (T.input z)‖ ≤ M := fun i w h1 h2 => by
    rw [hjet i w]
    exact hbase i w h1 h2
  exact ⟨hK y V (T.input z) hV hx hy hyU hyb hjets (Sum.inl p) v hv,
    fun i => hK y V (T.input z) hV hx hy hyU hyb hjets (Sum.inr (p, i)) v hv⟩

#print axioms restrictSource
#print axioms requestedMainLabel_source
#print axioms exists_family_jet_bound
#print axioms exists_coeffJetBound

end Hilbert16.CleanRoom.PositiveAnalytic
