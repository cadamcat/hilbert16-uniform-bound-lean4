import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ArgumentRemainder
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedRawTaylorRepresentatives
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ZeroCompletedTree
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.CompletedRawTaylorSources
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticExponents
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNonOwning
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNonOwningBound
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwning
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwningAt
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticRecenter
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticRecenterBounds
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSeries
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSeriesIndex
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSplitBounds
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticTransitionJets
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.PrefixSupport
/-! # The non-owning transition of the analytic output at a point of a test

At a point of a band, the members' raws at both zero prefixes, at the letters of the prefix and
at the letters of the next layer are read at representatives of the frame's determinations. The
output's parent raw is the coefficient at the prefix of the composed series of the parent
letters, and each retained child of the output is the coefficient of the composed series of the
next letters. The output's differentiated transition remainder is therefore bounded by the
recentering changes, the members' differentiated transition remainders at the letters, and the
members' weighted next letters.
Source: `04-calculus.tex:245–313,616–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Metric Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.AnalyticOperations Hilbert16.AnalyticOperations.ArgumentTaylor
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}
  {Rq : PacketRequest m n k b} {T : PacketTest F n b Rq}

/-- The jet of a member's weighted letter of the next layer at a point of a band. -/
def weightedJet {C' : PacketCore Tag F n b} (E : PacketEvaluation C' T) (sign : Bool) (j : Fin m)
    (l : Retest.FlagExponent (j.val + 1)) (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  ((wordSplits w).map fun qp => transitionWeightJet E sign j (lastExponent j.val l) qp.1 z *
    (E.raw sign ⟨⟨j.val + 1, by omega⟩, exponentCoordinates (j.val + 1) l⟩).jet qp.2 z).sum

/-- The last exponents of the next letters over a projected letter. -/
def fiberTerms {j : ℕ} (L' : Finset (Retest.FlagExponent (j + 1))) (ν : Retest.FlagExponent j) :
    Finset ℝ :=
  (L'.filter fun l => prefixProjection j l = ν).image (lastExponent j)

/-- No colored sequence of parent letters longer than the completed words reaches the prefix. -/
theorem sequences_eq_empty {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}
    (L : Fin s → Finset (Retest.FlagExponent d.val))
    (hsupp : ∀ i, ∀ ν ∈ L i, ν ∈ completedPositivePrefixSupport A sign d ∧
      reachableRawPrefix (zeroCompletedTree (A.core i).tree) sign (Nat.le_of_lt_succ d.isLt)
        (exponentCoordinates d.val ν))
    {K₀ : ℕ} (hlength : ∀ p : CompletedPrefixTaylorIndex A sign d μ, p.1.val.length ≤ K₀) :
    ∀ k, K₀ < k → ∀ c₁ : Fin k → Fin s, sequences L c₁ (exponentOfCoordinates d.val μ) = ∅ := by
  intro k hk c₁
  apply Finset.eq_empty_of_forall_notMem
  intro ν hν
  obtain ⟨hL, hsum⟩ := mem_sequences hν
  have h := hlength (ofSequence (A := A) (sign := sign) (μ := μ) L hsupp ⟨k, c₁, ν⟩ hL hsum)
  change (List.ofFn ν).length ≤ K₀ at h
  rw [List.length_ofFn] at h
  omega

/-- The weighted letter of a member at a representative has the member's weighted jet. -/
theorem weightedLetter_jet {C' : PacketCore Tag F n b} (Eout : PacketEvaluation C T)
    (E : PacketEvaluation C' T)
    (sign : Bool) (j : Fin m) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain)
    (hlog : ∀ u, (E.logarithm sign j j).jet u z = (Eout.logarithm sign j j).jet u z)
    (room : CurrentRoom C sign j) (htag : room.lift = Eout.lift sign j)
    {W : Set (ComplexSpace (n + k))} (hW : IsOpen W) (hxW : T.input z ∈ W)
    (hWroom : W ⊆ room.domain) (l : Retest.FlagExponent (j.val + 1))
    {g : ComplexSpace (n + k) → ℂ} (hg : ContDiffOn ℝ (⊤ : ℕ∞) g W)
    (hgj : ∀ w, (E.raw sign ⟨⟨j.val + 1, by omega⟩, exponentCoordinates (j.val + 1) l⟩).jet w z =
      complexIndependentJet w g (T.input z))
    (w : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet w
        (fun x => Complex.exp (-(lastExponent j.val l : ℂ) * room.scaleValue j x) * g x)
        (T.input z) = weightedJet E sign j l w z := by
  rw [weightedChild_jet Eout sign j (lastExponent j.val l) hz room htag hW hxW hWroom hg w]
  unfold weightedJet
  apply congrArg List.sum
  apply List.map_congr_left
  intro qp _
  rw [transitionWeightJet_congr_logarithm Eout E sign j _ qp.1 z (fun u => (hlog u).symm),
    hgj qp.2]

/-- A coefficient of a composed series of smooth letters is smooth. -/
theorem polyAlg_coeff_smooth {d : ℕ} {Γ : Type} [AddCommMonoid Γ] [DecidableEq Γ]
    {V : Set (ComplexSpace d)} {U : Set (ComplexSpace s)} {f : ComplexSpace s → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (N : ℕ) {y : ComplexSpace d → ComplexSpace s}
    (hy : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => y x i) V) (hyU : MapsTo y V U)
    (L : Fin s → Finset Γ) {v : Fin s → Γ → ComplexSpace d → ℂ}
    (hv : ∀ i, ∀ ν ∈ L i, ContDiffOn ℝ (⊤ : ℕ∞) (v i ν) V) (μ : Γ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => (polyAlg N f (y x) (fun i => letterSeries (L i) (fun ν => v i ν x))).coeff μ) V := by
  have heq : (fun x => (polyAlg N f (y x) (fun i => letterSeries (L i) (fun ν => v i ν x))).coeff μ) =
      fun x => ∑ p ∈ Finset.range N, ∑ col : Fin p → Fin s,
        ((1 / (p.factorial : ℂ)) * analyticCoordinateJet (List.ofFn col) f (y x)) *
          seqCoeff L v col μ x := by
    funext x
    rw [polyAlg_letterSeries_coeff]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro col _
    rw [seqCoeff, sequences, Finset.sum_filter]
    ring
  rw [heq]
  exact ContDiffOn.sum fun p _ => ContDiffOn.sum fun col _ =>
    (coefficient_smooth hf p col hy hyU).mul (seqCoeff_smooth L hv col μ)

/-- **The non-owning transition of the analytic output at one point.** At a point of the band
room of `j`, where the members cover both zero prefixes and all parent and next letters at the
frame's determinations, and the output covers its parent and its retained children, the output's
differentiated transition remainder at a prefix `μ` is bounded by the split estimate and by the
weighted next coefficients beyond the retained exponents. The inputs are bounds on the
recentering changes (`hgap`), the recentered Taylor polynomials (`hpoly`), the coefficients of
the operation (`hcoeff`), the members' parent letters (`hb`), their weighted next letters over a
parent letter (`ht`), the members' differentiated transition remainders over the parent letters
(`hd`) and the members' weighted next letters (`hwb`).
Source: `04-calculus.tex:245–313,616–652`. -/
theorem nonowning_transition_at (H : RegularOperation A B) (rm : Room A H.domain)
    (Eout : PacketEvaluation (core H rm) T) (Emem : ∀ i, PacketEvaluation (A.core i) T)
    (sign : Bool) (j : Fin m) (μ : Space j.val) (budget : ℝ) (S : Finset ℝ)
    (L : Fin s → Finset (Retest.FlagExponent j.val))
    (L' : Fin s → Finset (Retest.FlagExponent (j.val + 1))) (N K₀ : ℕ)
    (hsupp : ∀ i, ∀ ν ∈ L i, ν ∈ completedPositivePrefixSupport A sign j.castSucc ∧
      reachableRawPrefix (zeroCompletedTree (A.core i).tree) sign
        (Nat.le_of_lt_succ j.castSucc.isLt) (exponentCoordinates j.castSucc.val ν))
    (hcover : ∀ (p : CompletedPrefixTaylorIndex A sign j.castSucc μ) (q : Fin p.1.val.length),
      p.1.val.get q ∈ L (p.2.val q))
    (hlength : ∀ p : CompletedPrefixTaylorIndex A sign j.castSucc μ, p.1.val.length ≤ K₀)
    (hK₀N : K₀ < N)
    (hsupp' : ∀ i, ∀ l ∈ L' i, l ∈ completedPositivePrefixSupport A sign ⟨j.val + 1, by omega⟩ ∧
      reachableRawPrefix (zeroCompletedTree (A.core i).tree) sign
        (Nat.le_of_lt_succ (⟨j.val + 1, by omega⟩ : Fin (m + 1)).isLt)
        (exponentCoordinates (j.val + 1) l))
    (hcover' : ∀ c ∈ S, ∀ (p : CompletedPrefixTaylorIndex A sign ⟨j.val + 1, by omega⟩
      (Fin.snoc μ c)) (q : Fin p.1.val.length), p.1.val.get q ∈ L' (p.2.val q))
    (hlength' : ∀ c ∈ S, ∀ p : CompletedPrefixTaylorIndex A sign ⟨j.val + 1, by omega⟩
      (Fin.snoc μ c), p.1.val.length < N)
    (hL : ∀ i, ∀ l ∈ L' i, prefixProjection j.val l ≠ 0 → prefixProjection j.val l ∈ L i)
    (hhigh : ∀ l ∈ (letterSums L' N).filter
        (fun l => prefixProjection j.val l = exponentOfCoordinates j.val μ),
      lastExponent j.val l ∉ S → budget + 1 ≤ lastExponent j.val l)
    {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain)
    (hLpar : ∀ i (ν : Space j.val), ((Emem i).raw sign ⟨j.castSucc, ν⟩).lift =
      (Eout.raw sign ⟨j.castSucc, μ⟩).lift)
    (hLchild : ∀ i (lc : Space (j.val + 1)) (c : ℝ),
      ((Emem i).raw sign ⟨⟨j.val + 1, by omega⟩, lc⟩).lift =
        (Eout.raw sign (PacketLabel.child j μ c)).lift)
    (hlog : ∀ i u, ((Emem i).logarithm sign j j).jet u z = (Eout.logarithm sign j j).jet u z)
    (hzP : z ∈ Eout.domain sign ⟨j.castSucc, μ⟩)
    (hzS : ∀ c ∈ S, z ∈ Eout.domain sign (PacketLabel.child j μ c))
    (hz0 : ∀ i, z ∈ (Emem i).domain sign ⟨j.castSucc, 0⟩)
    (hz1 : ∀ i, z ∈ (Emem i).domain sign ⟨⟨j.val + 1, by omega⟩, 0⟩)
    (hzb : ∀ i, ∀ ν ∈ L i, z ∈ (Emem i).domain sign ⟨j.castSucc, exponentCoordinates j.val ν⟩)
    (hza : ∀ i, ∀ l ∈ L' i,
      z ∈ (Emem i).domain sign ⟨⟨j.val + 1, by omega⟩, exponentCoordinates (j.val + 1) l⟩)
    (hU0 : (fun i => ((Emem i).raw sign ⟨j.castSucc, 0⟩).jet [] z) ∈ H.domain)
    (hU1 : (fun i => ((Emem i).raw sign ⟨⟨j.val + 1, by omega⟩, 0⟩).jet [] z) ∈ H.domain)
    {r : ℕ} {G Hb M ε K Mw η Tsc : ℝ} (hG : 0 ≤ G) (hHb : 0 ≤ Hb) (hM : 1 ≤ M) (hε : 0 ≤ ε)
    (hK : 0 ≤ K) (hMw : 0 ≤ Mw) (hη : 0 ≤ η) (hT : 0 ≤ Tsc) (hNη : (N : ℝ) * η ≤ 1)
    (hgap : ∀ (yj y' δ : ComplexSpace (n + k) → ComplexSpace s) (V : Set (ComplexSpace (n + k))),
      IsOpen V → T.input z ∈ V → (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => yj x i) V) →
      (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => y' x i) V) →
      (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => δ x i) V) →
      MapsTo yj V H.domain → MapsTo y' V H.domain →
      (∀ i w, complexIndependentJet w (fun x => yj x i) (T.input z) =
        ((Emem i).raw sign ⟨j.castSucc, 0⟩).jet w z) →
      (∀ i w, complexIndependentJet w (fun x => y' x i) (T.input z) =
        ((Emem i).raw sign ⟨⟨j.val + 1, by omega⟩, 0⟩).jet w z) →
      (∀ i w, complexIndependentJet w (fun x => δ x i) (T.input z) =
        ∑ l ∈ (L' i).filter (fun l => prefixProjection j.val l = 0),
          weightedJet (Emem i) sign j l w z) →
      ∀ p ≤ K₀, ∀ c₁ : Fin p → Fin s, ∀ w : List (ComplexDerivativeSlot (n + k)),
        w.length ≤ r →
        ‖complexIndependentJet w (fun x => analyticCoordinateJet (List.ofFn c₁) H.value (yj x) -
          polynomial (N - p) (analyticCoordinateJet (List.ofFn c₁) H.value) (y' x) (δ x))
          (T.input z)‖ ≤ G)
    (hpoly : ∀ (y' δ : ComplexSpace (n + k) → ComplexSpace s) (V : Set (ComplexSpace (n + k))),
      IsOpen V → T.input z ∈ V → (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => y' x i) V) →
      (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => δ x i) V) → MapsTo y' V H.domain →
      (∀ i w, complexIndependentJet w (fun x => y' x i) (T.input z) =
        ((Emem i).raw sign ⟨⟨j.val + 1, by omega⟩, 0⟩).jet w z) →
      (∀ i w, complexIndependentJet w (fun x => δ x i) (T.input z) =
        ∑ l ∈ (L' i).filter (fun l => prefixProjection j.val l = 0),
          weightedJet (Emem i) sign j l w z) →
      ∀ p ≤ K₀, ∀ c₁ : Fin p → Fin s, ∀ w : List (ComplexDerivativeSlot (n + k)),
        w.length ≤ r →
        ‖complexIndependentJet w (fun x => polynomial (N - p)
          (analyticCoordinateJet (List.ofFn c₁) H.value) (y' x) (δ x)) (T.input z)‖ ≤ Hb)
    (hcoeff : ∀ (y' : ComplexSpace (n + k) → ComplexSpace s) (V : Set (ComplexSpace (n + k))),
      IsOpen V → T.input z ∈ V → (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => y' x i) V) →
      MapsTo y' V H.domain →
      (∀ i w, complexIndependentJet w (fun x => y' x i) (T.input z) =
        ((Emem i).raw sign ⟨⟨j.val + 1, by omega⟩, 0⟩).jet w z) →
      ∀ p < N, ∀ col : Fin p → Fin s, ∀ w : List (ComplexDerivativeSlot (n + k)),
        w.length ≤ r →
        ‖complexIndependentJet w (fun x => (1 / (p.factorial : ℂ)) *
          analyticCoordinateJet (List.ofFn col) H.value (y' x)) (T.input z)‖ ≤ K)
    (hb : ∀ i, ∀ ν ∈ L i, ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ r →
      ‖((Emem i).raw sign ⟨j.castSucc, exponentCoordinates j.val ν⟩).jet w z‖ ≤ M)
    (ht : ∀ i, ∀ ν ∈ L i, ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ r →
      ‖∑ l ∈ (L' i).filter (fun l => prefixProjection j.val l = ν),
        weightedJet (Emem i) sign j l w z‖ ≤ M)
    (hd : ∀ i, ∀ ν ∈ L i, ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ r →
      ‖transitionRemainderJet (Emem i) ⟨sign, j, exponentCoordinates j.val ν, budget⟩
        (fiberTerms (L' i) ν) w z‖ ≤ ε)
    (hwb : ∀ i, ∀ l ∈ L' i, ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ r →
      ‖weightedJet (Emem i) sign j l w z‖ ≤ Mw * Real.exp (-(lastExponent j.val l - η) * Tsc))
    (w : List (ComplexDerivativeSlot (n + k))) (hw : w.length ≤ r) :
    ‖transitionRemainderJet Eout ⟨sign, j, μ, budget⟩ S w z‖ ≤
      splitConstant s r K₀ (∑ i, ((L i).card : ℝ)) M * (G + Hb * ε) +
        ((((letterSums L' N).filter
          (fun l => prefixProjection j.val l = exponentOfCoordinates j.val μ)).filter
            (fun l => lastExponent j.val l ∉ S)).card : ℝ) *
          (highConstant s N r K (∑ i, ((L' i).card : ℝ)) Mw * Real.exp (-budget * Tsc)) := by
  classical
  let x := T.input z
  let d₁ : Fin (m + 1) := ⟨j.val + 1, by omega⟩
  /- Representatives of the members. -/
  let u0Sample (i : Fin s) := ((Emem i).raw sign ⟨j.castSucc, 0⟩).sample_representative (hz0 i)
  let u0Rep (i : Fin s) := (u0Sample i).choose
  have u0Spec : ∀ i w, ((Emem i).raw sign ⟨j.castSucc, 0⟩).jet w z = complexIndependentJet w
      (((A.core i).raw sign ⟨j.castSucc, 0⟩).value (u0Rep i).representative) x :=
    fun i => (u0Sample i).choose_spec
  let u1Sample (i : Fin s) := ((Emem i).raw sign ⟨d₁, 0⟩).sample_representative (hz1 i)
  let u1Rep (i : Fin s) := (u1Sample i).choose
  have u1Spec : ∀ i w, ((Emem i).raw sign ⟨d₁, 0⟩).jet w z = complexIndependentJet w
      (((A.core i).raw sign ⟨d₁, 0⟩).value (u1Rep i).representative) x :=
    fun i => (u1Sample i).choose_spec
  let bSample (i : Fin s) (ν : Retest.FlagExponent j.val) (hν : ν ∈ L i) :=
    ((Emem i).raw sign ⟨j.castSucc, exponentCoordinates j.val ν⟩).sample_representative
      (hzb i ν hν)
  have bSpec : ∀ i ν hν w,
      ((Emem i).raw sign ⟨j.castSucc, exponentCoordinates j.val ν⟩).jet w z =
        complexIndependentJet w (((A.core i).raw sign ⟨j.castSucc, exponentCoordinates j.val ν⟩).value
          (bSample i ν hν).choose.representative) x := fun i ν hν => (bSample i ν hν).choose_spec
  let aSample (i : Fin s) (l : Retest.FlagExponent (j.val + 1)) (hl : l ∈ L' i) :=
    ((Emem i).raw sign ⟨d₁, exponentCoordinates (j.val + 1) l⟩).sample_representative (hza i l hl)
  have aSpec : ∀ i l hl w,
      ((Emem i).raw sign ⟨d₁, exponentCoordinates (j.val + 1) l⟩).jet w z =
        complexIndependentJet w (((A.core i).raw sign ⟨d₁, exponentCoordinates (j.val + 1) l⟩).value
          (aSample i l hl).choose.representative) x := fun i l hl => (aSample i l hl).choose_spec
  let yj : ComplexSpace (n + k) → ComplexSpace s := fun x i =>
    ((A.core i).raw sign ⟨j.castSucc, 0⟩).value (u0Rep i).representative x
  let y' : ComplexSpace (n + k) → ComplexSpace s := fun x i =>
    ((A.core i).raw sign ⟨d₁, 0⟩).value (u1Rep i).representative x
  let bFun (i : Fin s) (ν : Retest.FlagExponent j.val) : ComplexSpace (n + k) → ℂ :=
    if hν : ν ∈ L i then
      ((A.core i).raw sign ⟨j.castSucc, exponentCoordinates j.val ν⟩).value
        (bSample i ν hν).choose.representative
    else fun _ => 0
  have bFun_eq : ∀ i ν (hν : ν ∈ L i), bFun i ν =
      ((A.core i).raw sign ⟨j.castSucc, exponentCoordinates j.val ν⟩).value
        (bSample i ν hν).choose.representative := fun i ν hν => dif_pos hν
  let aFun (i : Fin s) (l : Retest.FlagExponent (j.val + 1)) : ComplexSpace (n + k) → ℂ :=
    if hl : l ∈ L' i then
      ((A.core i).raw sign ⟨d₁, exponentCoordinates (j.val + 1) l⟩).value
        (aSample i l hl).choose.representative
    else fun _ => 0
  have aFun_eq : ∀ i l (hl : l ∈ L' i), aFun i l =
      ((A.core i).raw sign ⟨d₁, exponentCoordinates (j.val + 1) l⟩).value
        (aSample i l hl).choose.representative := fun i l hl => dif_pos hl
  /- The weight room of the frame and the common open room. -/
  obtain ⟨roomC, hxroom, htag, -, -⟩ := exists_band_room Eout sign j hz
  let Z : ComplexSpace (n + k) → ℂ := roomC.scaleValue j
  let V0 : Set (ComplexSpace (n + k)) := roomC.domain ∩
    ((⋂ i, ((A.core i).raw sign ⟨j.castSucc, 0⟩).domain (u0Rep i).representative) ∩
      ((⋂ i, ((A.core i).raw sign ⟨d₁, 0⟩).domain (u1Rep i).representative) ∩
        ((⋂ i, ⋂ ν : ↥(L i), ((A.core i).raw sign ⟨j.castSucc, exponentCoordinates j.val ν.val⟩).domain
            (bSample i ν.val ν.property).choose.representative) ∩
          ⋂ i, ⋂ l : ↥(L' i),
            ((A.core i).raw sign ⟨d₁, exponentCoordinates (j.val + 1) l.val⟩).domain
              (aSample i l.val l.property).choose.representative)))
  have hV0 : IsOpen V0 := roomC.domain_open.inter
    ((isOpen_iInter_of_finite fun i => ((A.core i).raw sign _).domain_open _).inter
      ((isOpen_iInter_of_finite fun i => ((A.core i).raw sign _).domain_open _).inter
        ((isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun ν =>
            ((A.core i).raw sign _).domain_open _).inter
          (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun l =>
            ((A.core i).raw sign _).domain_open _))))
  have hyjV0 : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => yj x i) V0 := fun i =>
    (((A.core i).raw sign _).smooth _).mono fun x hx => mem_iInter.mp hx.2.1 i
  have hy'V0 : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => y' x i) V0 := fun i =>
    (((A.core i).raw sign _).smooth _).mono fun x hx => mem_iInter.mp hx.2.2.1 i
  have hyjcont : ContinuousOn yj V0 := continuousOn_pi.mpr fun i => (hyjV0 i).continuousOn
  have hy'cont : ContinuousOn y' V0 := continuousOn_pi.mpr fun i => (hy'V0 i).continuousOn
  let V1 := V0 ∩ yj ⁻¹' H.domain
  have hV1 : IsOpen V1 := hyjcont.isOpen_inter_preimage hV0 H.domain_open
  let V := V1 ∩ y' ⁻¹' H.domain
  have hV : IsOpen V := (hy'cont.mono inter_subset_left).isOpen_inter_preimage hV1 H.domain_open
  have hVV0 : V ⊆ V0 := fun x hx => hx.1.1
  have hyjx : yj x = fun i => ((Emem i).raw sign ⟨j.castSucc, 0⟩).jet [] z :=
    funext fun i => (u0Spec i []).symm
  have hy'x : y' x = fun i => ((Emem i).raw sign ⟨d₁, 0⟩).jet [] z :=
    funext fun i => (u1Spec i []).symm
  have hxV : x ∈ V := by
    refine ⟨⟨⟨hxroom, mem_iInter.mpr fun i => (u0Rep i).contains,
      mem_iInter.mpr fun i => (u1Rep i).contains,
      mem_iInter.mpr fun i => mem_iInter.mpr fun ν => (bSample i ν.val ν.property).choose.contains,
      mem_iInter.mpr fun i => mem_iInter.mpr fun l =>
        (aSample i l.val l.property).choose.contains⟩, ?_⟩, ?_⟩
    · change yj x ∈ H.domain
      rw [hyjx]
      exact hU0
    · change y' x ∈ H.domain
      rw [hy'x]
      exact hU1
  have hVroom : V ⊆ roomC.domain := fun x hx => hx.1.1.1
  have hyj : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => yj x i) V := fun i => (hyjV0 i).mono hVV0
  have hy' : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => y' x i) V := fun i => (hy'V0 i).mono hVV0
  have hyjU : MapsTo yj V H.domain := fun x hx => hx.1.2
  have hy'U : MapsTo y' V H.domain := fun x hx => hx.2
  have hbs : ∀ i, ∀ ν ∈ L i, ContDiffOn ℝ (⊤ : ℕ∞) (bFun i ν) V := by
    intro i ν hν
    rw [bFun_eq i ν hν]
    exact (((A.core i).raw sign _).smooth _).mono fun x hx =>
      mem_iInter.mp (mem_iInter.mp (hVV0 hx).2.2.2.1 i) ⟨ν, hν⟩
  have has : ∀ i, ∀ l ∈ L' i, ContDiffOn ℝ (⊤ : ℕ∞) (aFun i l) V := by
    intro i l hl
    rw [aFun_eq i l hl]
    exact (((A.core i).raw sign _).smooth _).mono fun x hx =>
      mem_iInter.mp (mem_iInter.mp (hVV0 hx).2.2.2.2 i) ⟨l, hl⟩
  have hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z V := (roomC.scale_smooth j).mono hVroom
  have hbJ : ∀ i ν (hν : ν ∈ L i) w,
      ((Emem i).raw sign ⟨j.castSucc, exponentCoordinates j.val ν⟩).jet w z =
        complexIndependentJet w (bFun i ν) x := fun i ν hν w => by
    rw [bFun_eq i ν hν]
    exact bSpec i ν hν w
  have haJ : ∀ i l (hl : l ∈ L' i) w,
      ((Emem i).raw sign ⟨d₁, exponentCoordinates (j.val + 1) l⟩).jet w z =
        complexIndependentJet w (aFun i l) x := fun i l hl w => by
    rw [aFun_eq i l hl]
    exact aSpec i l hl w
  /- The output's parent representative and its value. -/
  have hargP : (fun i => (relift (u0Rep i) (hLpar i 0)).value) ∈ H.domain := by
    change yj x ∈ H.domain
    rw [hyjx]
    exact hU0
  let PRep : RepresentativeAt ((core H rm).raw sign ⟨j.castSucc, μ⟩)
      (Eout.raw sign ⟨j.castSucc, μ⟩).lift x :=
    Hilbert16.AnalyticOperations.OrdinaryData.completedRawTaylorSourceAt H sign j.castSucc μ _ x (fun i => relift (u0Rep i) (hLpar i 0))
      (fun p q => relift (bSample (p.2.val q) (p.1.val.get q) (hcover p q)).choose (hLpar _ _))
      hargP
  let parentF : ComplexSpace (n + k) → ℂ := fun x' =>
    (polyAlg N H.value (yj x') (fun i => letterSeries (L i) (fun ν => bFun i ν x'))).coeff
      (exponentOfCoordinates j.val μ)
  have hPvalue : ∀ x', ((core H rm).raw sign ⟨j.castSucc, μ⟩).value PRep.representative x' =
      parentF x' := by
    intro x'
    have hv : ∀ (p : CompletedPrefixTaylorIndex A sign j.castSucc μ) (q : Fin p.1.val.length),
        ((A.core (p.2.val q)).raw sign
          ⟨j.castSucc, exponentCoordinates j.castSucc.val (p.1.val.get q)⟩).value
            (PRep.representative.factor p q) x' = bFun (p.2.val q) (p.1.val.get q) x' := by
      intro p q
      rw [bFun_eq _ _ (hcover p q)]
      rfl
    exact completed_value_eq_coeff PRep.representative H.value x' L N hsupp hcover
      (fun p => lt_of_le_of_lt (hlength p) hK₀N) (fun i ν => bFun i ν x') hv
  /- The output's child representatives and their values. -/
  have hargC : ∀ c, (fun i => (relift (u1Rep i) (hLchild i 0 c)).value) ∈ H.domain := by
    intro c
    change y' x ∈ H.domain
    rw [hy'x]
    exact hU1
  let CRep (c : ℝ) (hc : c ∈ S) : RepresentativeAt ((core H rm).raw sign (PacketLabel.child j μ c))
      (Eout.raw sign (PacketLabel.child j μ c)).lift x :=
    Hilbert16.AnalyticOperations.OrdinaryData.completedRawTaylorSourceAt H sign d₁ (Fin.snoc μ c) _ x
      (fun i => relift (u1Rep i) (hLchild i 0 c))
      (fun p q => relift (aSample (p.2.val q) (p.1.val.get q) (hcover' c hc p q)).choose
        (hLchild _ _ c)) (hargC c)
  let childF (c : ℝ) : ComplexSpace (n + k) → ℂ := fun x' =>
    (polyAlg N H.value (y' x') (fun i => letterSeries (L' i) (fun l => aFun i l x'))).coeff
      (childExponent j.val μ c)
  have hCvalue : ∀ c (hc : c ∈ S) x', ((core H rm).raw sign (PacketLabel.child j μ c)).value
      (CRep c hc).representative x' = childF c x' := by
    intro c hc x'
    have hv : ∀ (p : CompletedPrefixTaylorIndex A sign d₁ (Fin.snoc μ c)) (q : Fin p.1.val.length),
        ((A.core (p.2.val q)).raw sign
          ⟨d₁, exponentCoordinates d₁.val (p.1.val.get q)⟩).value
            ((CRep c hc).representative.factor p q) x' = aFun (p.2.val q) (p.1.val.get q) x' := by
      intro p q
      rw [aFun_eq _ _ (hcover' c hc p q)]
      rfl
    exact completed_value_eq_coeff (CRep c hc).representative H.value x' L' N hsupp'
      (hcover' c hc) (hlength' c hc) (fun i l => aFun i l x') hv
  /- The output's transition remainder as one derivative. -/
  have hparent_smooth : ContDiffOn ℝ (⊤ : ℕ∞) parentF V :=
    polyAlg_coeff_smooth H.analytic N hyj hyjU L hbs _
  have hchild_smooth : ∀ c ∈ S, ContDiffOn ℝ (⊤ : ℕ∞) (childF c) V := fun c _ =>
    polyAlg_coeff_smooth H.analytic N hy' hy'U L' has _
  have hparent_jet : ∀ w, (Eout.raw sign ⟨j.castSucc, μ⟩).jet w z =
      complexIndependentJet w parentF x := by
    intro w
    rw [evaluation_jet_at_representative (Eout.raw sign ⟨j.castSucc, μ⟩) hzP PRep w]
    exact jet_congr isOpen_univ (fun x' _ => hPvalue x') w (mem_univ _)
  have hchild_jet : ∀ c ∈ S, ∀ w, (Eout.raw sign (PacketLabel.child j μ c)).jet w z =
      complexIndependentJet w (childF c) x := by
    intro c hc w
    rw [evaluation_jet_at_representative (Eout.raw sign (PacketLabel.child j μ c)) (hzS c hc)
      (CRep c hc) w]
    exact jet_congr isOpen_univ (fun x' _ => hCvalue c hc x') w (mem_univ _)
  have hout := transitionRemainderJet_eq Eout ⟨sign, j, μ, budget⟩ S hz roomC htag hV hxV hVroom
    hparent_smooth hchild_smooth hparent_jet hchild_jet w
  rw [hout]
  /- Jets of the weighted letters. -/
  have hwJ : ∀ i, ∀ l ∈ L' i, ∀ w,
      complexIndependentJet w (weightedLetter (lastExponent j.val) Z aFun i l) x =
        weightedJet (Emem i) sign j l w z := fun i l hl w =>
    weightedLetter_jet Eout (Emem i) sign j hz (hlog i) roomC htag hV hxV hVroom l (has i l hl)
      (haJ i l hl) w
  have hfiberJ : ∀ i (ν : Retest.FlagExponent j.val) w,
      complexIndependentJet w (fiberLetter (prefixProjection j.val) (lastExponent j.val) Z L' aFun i ν) x =
        ∑ l ∈ (L' i).filter (fun l => prefixProjection j.val l = ν),
          weightedJet (Emem i) sign j l w z := by
    intro i ν w
    have hsm : ∀ l ∈ (L' i).filter (fun l => prefixProjection j.val l = ν),
        ContDiffOn ℝ (⊤ : ℕ∞) (weightedLetter (lastExponent j.val) Z aFun i l) V := fun l hl =>
      weightedLetter_smooth (lastExponent j.val) hZ has i l (Finset.mem_filter.mp hl).1
    rw [show fiberLetter (prefixProjection j.val) (lastExponent j.val) Z L' aFun i ν = fun x =>
      ∑ l ∈ (L' i).filter (fun l => prefixProjection j.val l = ν),
        weightedLetter (lastExponent j.val) Z aFun i l x from rfl, jet_sum hV _ _ hsm w hxV]
    exact Finset.sum_congr rfl fun l hl => hwJ i l (Finset.mem_filter.mp hl).1 w
  have hshiftJ : ∀ i w, complexIndependentJet w
      (fun x => shiftTuple (prefixProjection j.val) (lastExponent j.val) Z L' aFun x i) x =
        ∑ l ∈ (L' i).filter (fun l => prefixProjection j.val l = 0),
          weightedJet (Emem i) sign j l w z := fun i w => hfiberJ i 0 w
  have hshift : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => shiftTuple (prefixProjection j.val) (lastExponent j.val) Z L' aFun x i) V :=
    shiftTuple_smooth (prefixProjection j.val) (lastExponent j.val) hZ has
  /- The members' transitions over the parent letters. -/
  have hdJ : ∀ i, ∀ ν ∈ L i, ∀ w, complexIndependentJet w (fun x => bFun i ν x -
      fiberLetter (prefixProjection j.val) (lastExponent j.val) Z L' aFun i ν x) x =
        transitionRemainderJet (Emem i) ⟨sign, j, exponentCoordinates j.val ν, budget⟩
          (fiberTerms (L' i) ν) w z := by
    intro i ν hν w
    let α := exponentCoordinates j.val ν
    have hfib : ∀ c ∈ fiberTerms (L' i) ν, childExponent j.val α c ∈ L' i ∧
        lastExponent j.val (childExponent j.val α c) = c := by
      intro c hc
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨hlL, hlν⟩ := Finset.mem_filter.mp hl
      have heq : childExponent j.val α (lastExponent j.val l) = l := by
        conv_rhs => rw [eq_childExponent j.val l]
        rw [hlν]
      rw [heq]
      exact ⟨hlL, rfl⟩
    have hchild0 : ∀ c ∈ fiberTerms (L' i) ν,
        ContDiffOn ℝ (⊤ : ℕ∞) (aFun i (childExponent j.val α c)) V := fun c hc =>
      has i _ (hfib c hc).1
    have hchildJ : ∀ c ∈ fiberTerms (L' i) ν, ∀ w',
        ((Emem i).raw sign (PacketLabel.child j α c)).jet w' z =
          complexIndependentJet w' (aFun i (childExponent j.val α c)) x := by
      intro c hc w'
      rw [child_label_eq j α c]
      exact haJ i _ (hfib c hc).1 w'
    have hm := transitionRemainderJet_eq_of_weights (Emem i) Eout
      ⟨sign, j, α, budget⟩ (fiberTerms (L' i) ν) hz (hlog i) roomC htag hV hxV hVroom
      (hbs i ν hν) hchild0 (hbJ i ν hν) hchildJ w
    rw [hm]
    apply jet_congr hV _ w hxV
    intro x' _
    have hinj : Set.InjOn (lastExponent j.val)
        (((L' i).filter fun l => prefixProjection j.val l = ν) : Set _) := by
      intro l₁ h₁ l₂ h₂ heq
      exact eq_of_prefix_last (((Finset.mem_filter.mp h₁).2).trans
        ((Finset.mem_filter.mp h₂).2).symm) heq
    simp only
    congr 1
    unfold fiberLetter scaleFiber fiberTerms
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro l hl
    have heq : childExponent j.val α (lastExponent j.val l) = l := by
      conv_rhs => rw [eq_childExponent j.val l]
      rw [(Finset.mem_filter.mp hl).2]
    rw [heq]
  /- The estimate. -/
  have h0 : ∀ i, (0 : Retest.FlagExponent j.val) ∉ L i := fun i h =>
    lt_irrefl _ (hsupp i 0 h).1.1
  have hι : ∀ c' ∈ S, prefixProjection j.val (childExponent j.val μ c') =
      exponentOfCoordinates j.val μ ∧ lastExponent j.val (childExponent j.val μ c') = c' :=
    fun c' _ => ⟨prefixProjection_childExponent _ _ _, lastExponent_childExponent _ _ _⟩
  have hιinv : ∀ l, prefixProjection j.val l = exponentOfCoordinates j.val μ →
      lastExponent j.val l ∈ S → l = childExponent j.val μ (lastExponent j.val l) := by
    intro l hl _
    conv_lhs => rw [eq_childExponent j.val l]
    rw [hl, exponentCoordinates_ofCoordinates]
  exact nonowning_jet_le hV H.analytic N K₀ (prefixProjection j.val) (lastExponent j.val) hZ hyj
    hyjU hy' hy'U L h0 hbs L' has hL (exponentOfCoordinates j.val μ) S (childExponent j.val μ)
    hι hιinv (parent := parentF) (child := childF) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    (sequences_eq_empty L hsupp hlength) hxV hG hHb hM hε hK hMw hη hT hNη
    (hgap yj y' _ V hV hxV hyj hy' hshift hyjU hy'U (fun i w => (u0Spec i w).symm)
      (fun i w => (u1Spec i w).symm) hshiftJ)
    (hpoly y' _ V hV hxV hy' hshift hy'U (fun i w => (u1Spec i w).symm) hshiftJ)
    (fun i ν hν w hw => by rw [← hbJ i ν hν w]; exact hb i ν hν w hw)
    (fun i ν hν w hw => by rw [hfiberJ i ν w]; exact ht i ν hν w hw)
    (fun i ν hν w hw => by rw [hdJ i ν hν w]; exact hd i ν hν w hw)
    (hcoeff y' V hV hxV hy' hy'U (fun i w => (u1Spec i w).symm))
    (fun i l hl w hw => by rw [hwJ i l hl w]; exact hwb i l hl w hw) hhigh w hw

#print axioms nonowning_transition_at

end Hilbert16.CleanRoom.PositiveAnalytic
