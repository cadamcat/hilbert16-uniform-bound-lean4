import Hilbert16.AnalyticOperations.LiftedRepresentatives
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ArgumentRemainder
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedOwningIndex
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedOwningTaylorCoefficient
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedRawTaylorRepresentatives
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FiniteProductJetBounds
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FiniteTaylorExpansion
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FiniteTaylorFibers
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.OwningExponentWords
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.PolynomialSubstitutionJets
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RemainderComposition
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Cast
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
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwning
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwningBounds
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticTransitionJets
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.Retest.PrefixSupport
/-! # The owning transition of the analytic output at a point of a test

At a point of an owning band, the members' zero-prefix raws, their next zero-prefix raws and
their retained positive children are read at representatives of the frame's determinations.
The output's parent raw is the operation at the zero-prefix tuple, and each retained child of
the output is the finite owning fiber of the next tuple and the members' children, at the same
representatives. The output's differentiated transition remainder is therefore bounded by the
Taylor remainder, by the members' differentiated transition remainders and by the members'
weighted children.
Source: `04-calculus.tex:245–313,623–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Metric Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.AnalyticOperations Hilbert16.AnalyticOperations.ArgumentTaylor
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}
  {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- Transport of a representative along an equality of lifted functions keeps its values. -/
theorem cast_valueFun {d : ℕ} {g h : LiftedFunction Tag d} {lift : Tag} {x : ComplexSpace d}
    (heq : g = h) (r : RepresentativeAt g lift x) :
    h.value (r.cast heq).representative = g.value r.representative := by
  cases heq
  rfl

/-- The same representative, recorded at an equal determination. -/
def relift {d : ℕ} {g : LiftedFunction Tag d} {lift lift' : Tag} {x : ComplexSpace d}
    (r : RepresentativeAt g lift x) (h : lift = lift') : RepresentativeAt g lift' x :=
  ⟨r.representative, r.contains, r.same_lift.trans h⟩

/-- The zero child of the zero prefix is the next zero prefix. -/
theorem zero_child_label (j : Fin m) :
    PacketLabel.child j (0 : Space j.val) 0 = (⟨⟨j.val + 1, by omega⟩, 0⟩ : PacketLabel m) := by
  unfold PacketLabel.child
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · simp

/-- A letter of an owning fiber is the label of its owning child. -/
theorem letter_label {sign : Bool} {j : Fin m} {a : ℝ}
    (p : CompletedPrefixTaylorIndex A sign ⟨j.val + 1, by omega⟩ (Fin.snoc 0 a))
    (q : Fin p.1.val.length) :
    PacketLabel.child j 0 (completedOwningScalar p q) =
      (⟨⟨j.val + 1, by omega⟩, exponentCoordinates (j.val + 1) (p.1.val.get q)⟩ :
        PacketLabel m) := by
  rw [(completedOwningScalar_spec p q).2.2.1, owningExponent_coordinates]
  rfl

/-- A letter of an owning fiber of a retained exponent is a retained child of its input. -/
theorem letter_mem_terms {sign : Bool} {j : Fin m} {a Mb : ℝ}
    (trunc : ∀ i, PrefixTruncation (A.core i).tree sign j 0 Mb) (ha : a ≤ Mb)
    (p : CompletedPrefixTaylorIndex A sign ⟨j.val + 1, by omega⟩ (Fin.snoc 0 a))
    (q : Fin p.1.val.length) :
    completedOwningScalar p q ∈ (trunc (p.2.val q)).terms := by
  have hspec := completedOwningScalar_spec p q
  refine ((trunc (p.2.val q)).exact_terms _).mpr ⟨hspec.2.2.2, ?_⟩
  exact lt_of_le_of_lt (hspec.2.1.trans ha) (trunc (p.2.val q)).deeper

/-- One output fiber is smooth where its tuple stays in the operation's domain. -/
theorem fiber_smooth {d : ℕ} {V : Set (ComplexSpace d)} {U : Set (ComplexSpace s)}
    {f : ComplexSpace s → ℂ} (hf : AnalyticOnNhd ℂ f U) (children : Fin s → Finset ℝ) (N : ℕ)
    {y : ComplexSpace d → ComplexSpace s}
    (hy : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => y x i) V) (hyU : MapsTo y V U)
    {value : Fin s → ℝ → ComplexSpace d → ℂ}
    (hval : ∀ i, ∀ a ∈ children i, ContDiffOn ℝ (⊤ : ℕ∞) (value i a) V) (a : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => finiteTaylorFiberCoefficient children N f (y x) (fun i c => value i c x) a) V := by
  classical
  unfold finiteTaylorFiberCoefficient
  apply ContDiffOn.sum
  intro u _
  unfold finiteTaylorCoefficient
  exact (contDiffOn_const.mul (coordinateJet_smooth hf _ hy hyU)).mul
    (contDiffOn_prod fun q _ => hval _ _ (u.2.2 q).property)

/-- **The owning transition of the analytic output at one point.** At a point of the band
room of `j`, where the members cover their zero prefix, their next zero prefix and their
retained children at the frame's determinations, and the output covers its parent and its
retained children, the output's differentiated transition remainder at the zero prefix is
bounded by the Taylor remainder of the operation (`hrem`), the members' differentiated
transition remainders (`hρ`) and the members' weighted children (`hchild`). The retained
exponents `S` of the output lie below the members' budget and below the owning depth `N cg`,
and every other exponent of the owning fibers is at least `budget + 1`.
Source: `04-calculus.tex:245–313,623–652`. -/
theorem owning_transition_at (H : RegularOperation A B) (rm : Room A H.domain)
    (Eout : PacketEvaluation (core H rm) T) (Emem : ∀ i, PacketEvaluation (A.core i) T)
    (sign : Bool) (j : Fin m) {Mb budget : ℝ}
    (trunc : ∀ i, PrefixTruncation (A.core i).tree sign j 0 Mb)
    (N : ℕ) {cg : ℝ} (hcg : 0 < cg)
    (hgap : ∀ i v, v ∈ (trunc i).terms.filter (0 < ·) → cg ≤ v)
    (S : Finset ℝ) (hSb : ∀ a ∈ S, a ≤ Mb) (hSN : ∀ a ∈ S, a < (N : ℝ) * cg)
    (hhigh : ∀ a ∈ finiteTaylorExponents (fun i => (trunc i).terms.filter (0 < ·)) N,
      a ∉ S → budget + 1 ≤ a)
    {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain)
    (hL0 : ∀ i, ((Emem i).raw sign ⟨j.castSucc, 0⟩).lift =
      (Eout.raw sign ⟨j.castSucc, 0⟩).lift)
    (hL1 : ∀ i c a, ((Emem i).raw sign (PacketLabel.child j 0 c)).lift =
      (Eout.raw sign (PacketLabel.child j 0 a)).lift)
    (hlog : ∀ i u, ((Emem i).logarithm sign j j).jet u z = (Eout.logarithm sign j j).jet u z)
    (hzP : z ∈ Eout.domain sign ⟨j.castSucc, 0⟩)
    (hzS : ∀ a ∈ S, z ∈ Eout.domain sign (PacketLabel.child j 0 a))
    (hz0 : ∀ i, z ∈ (Emem i).domain sign ⟨j.castSucc, 0⟩)
    (hz00 : ∀ i, z ∈ (Emem i).domain sign (PacketLabel.child j 0 0))
    (hzc : ∀ i, ∀ c ∈ (trunc i).terms, z ∈ (Emem i).domain sign (PacketLabel.child j 0 c))
    (hU0 : (fun i => ((Emem i).raw sign ⟨j.castSucc, 0⟩).jet [] z) ∈ H.domain)
    (hU1 : (fun i => ((Emem i).raw sign (PacketLabel.child j 0 0)).jet [] z) ∈ H.domain)
    {r : ℕ} {Tsc K Mc η ε Mp : ℝ} (hK : 0 ≤ K) (hMc : 0 ≤ Mc) (hη : 0 ≤ η) (hT : 0 ≤ Tsc)
    (hNη : (N : ℝ) * η ≤ 1) (hε : 0 ≤ ε) (hMp : 1 ≤ Mp)
    (hrem : ∀ (g : ComplexSpace (n + k) → ComplexSpace (s + s)) (V : Set (ComplexSpace (n + k))),
      IsOpen V → T.input z ∈ V → ContDiffOn ℝ (⊤ : ℕ∞) g V →
      MapsTo g V (ArgumentTaylor.room H.domain) →
      (∀ i w, complexIndependentJet w (fun x => g x (Fin.castAdd s i)) (T.input z) =
        ((Emem i).raw sign (PacketLabel.child j 0 0)).jet w z) →
      (∀ i w, complexIndependentJet w (fun x => g x (Fin.natAdd s i)) (T.input z) =
        ((Emem i).raw sign ⟨j.castSucc, 0⟩).jet w z -
          ((Emem i).raw sign (PacketLabel.child j 0 0)).jet w z) →
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ r →
        ‖complexIndependentJet w (remainder N H.value ∘ g) (T.input z)‖ ≤
          Real.exp (-budget * Tsc))
    (hcoeff : ∀ (g : ComplexSpace (n + k) → ComplexSpace s) (V : Set (ComplexSpace (n + k))),
      IsOpen V → T.input z ∈ V → (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x i) V) →
      MapsTo g V H.domain →
      (∀ i w, complexIndependentJet w (fun x => g x i) (T.input z) =
        ((Emem i).raw sign (PacketLabel.child j 0 0)).jet w z) →
      ∀ p < N, ∀ color : Fin p → Fin s, ∀ w : List (ComplexDerivativeSlot (n + k)),
        w.length ≤ r →
        ‖complexIndependentJet w (fun x => (1 / (p.factorial : ℂ)) *
          analyticCoordinateJet (List.ofFn color) H.value (g x)) (T.input z)‖ ≤ K)
    (hρ : ∀ i (w : List (ComplexDerivativeSlot (n + k))), w.length ≤ r →
      ‖transitionRemainderJet (Emem i) ⟨sign, j, 0, Mb⟩
        (insert 0 ((trunc i).terms.filter (0 < ·))) w z‖ ≤ ε)
    (hchild : ∀ i, ∀ c ∈ (trunc i).terms.filter (0 < ·),
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ r →
        ‖((wordSplits w).map fun qp => transitionWeightJet (Emem i) sign j c qp.1 z *
          ((Emem i).raw sign (PacketLabel.child j 0 c)).jet qp.2 z).sum‖ ≤
            Mc * Real.exp (-(c - η) * Tsc))
    (hF : ∀ i (w : List (ComplexDerivativeSlot (n + k))), w.length ≤ r →
      ‖((Emem i).raw sign ⟨j.castSucc, 0⟩).jet w z -
        ((Emem i).raw sign (PacketLabel.child j 0 0)).jet w z‖ ≤ Mp - ε)
    (w : List (ComplexDerivativeSlot (n + k))) (hw : w.length ≤ r) :
    ‖transitionRemainderJet Eout ⟨sign, j, 0, budget⟩ S w z‖ ≤
      (1 + fiberConstant (fun i => (trunc i).terms.filter (0 < ·)) N r K Mc) *
          Real.exp (-budget * Tsc) +
        substitutionJetConstant s N r K Mp * ε := by
  classical
  let x := T.input z
  let ch : Fin s → Finset ℝ := fun i => (trunc i).terms.filter (0 < ·)
  have hch : ∀ i c, c ∈ ch i → c ∈ (trunc i).terms := fun i c hc => (Finset.mem_filter.mp hc).1
  have hchpos : ∀ i c, c ∈ ch i → 0 < c := fun i c hc => (Finset.mem_filter.mp hc).2
  /- Representatives of the members. -/
  let u0Sample (i : Fin s) := ((Emem i).raw sign ⟨j.castSucc, 0⟩).sample_representative (hz0 i)
  let u0Rep (i : Fin s) := (u0Sample i).choose
  have u0Spec : ∀ i w, ((Emem i).raw sign ⟨j.castSucc, 0⟩).jet w z =
      complexIndependentJet w (((A.core i).raw sign ⟨j.castSucc, 0⟩).value (u0Rep i).representative) x :=
    fun i => (u0Sample i).choose_spec
  let kidSample (i : Fin s) (c : ℝ) (hc : z ∈ (Emem i).domain sign (PacketLabel.child j 0 c)) :=
    ((Emem i).raw sign (PacketLabel.child j 0 c)).sample_representative hc
  have kidSpec : ∀ i c hc w, ((Emem i).raw sign (PacketLabel.child j 0 c)).jet w z =
      complexIndependentJet w (((A.core i).raw sign (PacketLabel.child j 0 c)).value
        (kidSample i c hc).choose.representative) x :=
    fun i c hc => (kidSample i c hc).choose_spec
  let u0 : ComplexSpace (n + k) → ComplexSpace s := fun x i =>
    ((A.core i).raw sign ⟨j.castSucc, 0⟩).value (u0Rep i).representative x
  let y : ComplexSpace (n + k) → ComplexSpace s := fun x i =>
    ((A.core i).raw sign (PacketLabel.child j 0 0)).value
      (kidSample i 0 (hz00 i)).choose.representative x
  let kidFun (i : Fin s) (c : ℝ) : ComplexSpace (n + k) → ℂ :=
    if hc : c ∈ (trunc i).terms then
      ((A.core i).raw sign (PacketLabel.child j 0 c)).value
        (kidSample i c (hzc i c hc)).choose.representative
    else fun _ => 0
  have kidFun_eq : ∀ i c (hc : c ∈ (trunc i).terms), kidFun i c =
      ((A.core i).raw sign (PacketLabel.child j 0 c)).value
        (kidSample i c (hzc i c hc)).choose.representative := fun i c hc => dif_pos hc
  /- The weight room of the frame. -/
  obtain ⟨roomC, hxroom, htag, -, -⟩ := exists_band_room Eout sign j hz
  let Z : ComplexSpace (n + k) → ℂ := roomC.scaleValue j
  /- The common open room. -/
  let V0 : Set (ComplexSpace (n + k)) := roomC.domain ∩
    ((⋂ i, ((A.core i).raw sign ⟨j.castSucc, 0⟩).domain (u0Rep i).representative) ∩
      ((⋂ i, ((A.core i).raw sign (PacketLabel.child j 0 0)).domain
          (kidSample i 0 (hz00 i)).choose.representative) ∩
        ⋂ i, ⋂ c : ↥(ch i), ((A.core i).raw sign (PacketLabel.child j 0 c.val)).domain
          (kidSample i c.val (hzc i c.val (hch i c.val c.property))).choose.representative))
  have hV0 : IsOpen V0 := roomC.domain_open.inter
    ((isOpen_iInter_of_finite fun i => ((A.core i).raw sign _).domain_open _).inter
      ((isOpen_iInter_of_finite fun i => ((A.core i).raw sign _).domain_open _).inter
        (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun c =>
          ((A.core i).raw sign _).domain_open _)))
  have hu0V0 : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => u0 x i) V0 := fun i =>
    (((A.core i).raw sign _).smooth _).mono fun x hx => mem_iInter.mp hx.2.1 i
  have hyV0 : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => y x i) V0 := fun i =>
    (((A.core i).raw sign _).smooth _).mono fun x hx => mem_iInter.mp hx.2.2.1 i
  have hu0cont : ContinuousOn u0 V0 := continuousOn_pi.mpr fun i => (hu0V0 i).continuousOn
  have hycont : ContinuousOn y V0 := continuousOn_pi.mpr fun i => (hyV0 i).continuousOn
  let V1 := V0 ∩ u0 ⁻¹' H.domain
  have hV1 : IsOpen V1 := hu0cont.isOpen_inter_preimage hV0 H.domain_open
  let V := V1 ∩ y ⁻¹' H.domain
  have hV : IsOpen V := (hycont.mono inter_subset_left).isOpen_inter_preimage hV1 H.domain_open
  have hVV0 : V ⊆ V0 := fun x hx => hx.1.1
  have hu0x : u0 x = fun i => ((Emem i).raw sign ⟨j.castSucc, 0⟩).jet [] z :=
    funext fun i => (u0Spec i []).symm
  have hyx : y x = fun i => ((Emem i).raw sign (PacketLabel.child j 0 0)).jet [] z :=
    funext fun i => (kidSpec i 0 (hz00 i) []).symm
  have hxV : x ∈ V := by
    refine ⟨⟨⟨hxroom, mem_iInter.mpr fun i => (u0Rep i).contains,
      mem_iInter.mpr fun i => (kidSample i 0 (hz00 i)).choose.contains,
      mem_iInter.mpr fun i => mem_iInter.mpr fun c =>
        (kidSample i c.val (hzc i c.val (hch i c.val c.property))).choose.contains⟩, ?_⟩, ?_⟩
    · change u0 x ∈ H.domain
      rw [hu0x]
      exact hU0
    · change y x ∈ H.domain
      rw [hyx]
      exact hU1
  have hVroom : V ⊆ roomC.domain := fun x hx => hx.1.1.1
  have hu : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => u0 x i) V := fun i => (hu0V0 i).mono hVV0
  have hy : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => y x i) V := fun i => (hyV0 i).mono hVV0
  have huU : MapsTo u0 V H.domain := fun x hx => hx.1.2
  have hyU : MapsTo y V H.domain := fun x hx => hx.2
  have hval : ∀ i, ∀ c ∈ ch i, ContDiffOn ℝ (⊤ : ℕ∞) (kidFun i c) V := by
    intro i c hc
    rw [kidFun_eq i c (hch i c hc)]
    exact (((A.core i).raw sign _).smooth _).mono fun x hx =>
      mem_iInter.mp (mem_iInter.mp (hVV0 hx).2.2.2 i) ⟨c, hc⟩
  have hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z V := (roomC.scale_smooth j).mono hVroom
  /- The output's representatives and their values. -/
  have hμ0 : exponentOfCoordinates j.castSucc.val (0 : Space j.castSucc.val) = 0 :=
    exponentOfCoordinates_zero _
  have harg0 : (fun i => (relift (u0Rep i) (hL0 i)).value) ∈ H.domain := by
    change u0 x ∈ H.domain
    rw [hu0x]
    exact hU0
  let PRep : RepresentativeAt ((core H rm).raw sign ⟨j.castSucc, 0⟩)
      (Eout.raw sign ⟨j.castSucc, 0⟩).lift x :=
    Hilbert16.AnalyticOperations.OrdinaryData.completedRawTaylorSourceAt H sign j.castSucc 0 _ x (fun i => relift (u0Rep i) (hL0 i))
      (fun p q => Fin.elim0 (q.cast (length_eq_zero hμ0 p))) harg0
  have hPvalue : ∀ x', ((core H rm).raw sign ⟨j.castSucc, 0⟩).value PRep.representative x' =
      H.value (u0 x') := fun x' =>
    value_of_zero (A := A) hμ0 PRep.representative H.value x'
  have hbase_label : ∀ i, (A.core i).raw sign (PacketLabel.child j 0 0) =
      (A.core i).raw sign ⟨⟨j.val + 1, by omega⟩, 0⟩ := fun i =>
    congrArg ((A.core i).raw sign) (zero_child_label j)
  let CBase (a : ℝ) (i : Fin s) : RepresentativeAt ((A.core i).raw sign ⟨⟨j.val + 1, by omega⟩, 0⟩)
      (Eout.raw sign (PacketLabel.child j 0 a)).lift x :=
    relift ((kidSample i 0 (hz00 i)).choose.cast (hbase_label i)) (hL1 i 0 a)
  have hCBase : ∀ a i x', ((A.core i).raw sign ⟨⟨j.val + 1, by omega⟩, 0⟩).value
      (CBase a i).representative x' = y x' i := fun a i x' =>
    congrFun (cast_valueFun (hbase_label i) (kidSample i 0 (hz00 i)).choose) x'
  let CFactor (a : ℝ) (ha : a ≤ Mb)
      (p : CompletedPrefixTaylorIndex A sign ⟨j.val + 1, by omega⟩ (Fin.snoc 0 a))
      (q : Fin p.1.val.length) :
      RepresentativeAt ((A.core (p.2.val q)).raw sign
        ⟨⟨j.val + 1, by omega⟩, exponentCoordinates (j.val + 1) (p.1.val.get q)⟩)
        (Eout.raw sign (PacketLabel.child j 0 a)).lift x :=
    relift ((kidSample (p.2.val q) (completedOwningScalar p q)
      (hzc _ _ (letter_mem_terms trunc ha p q))).choose.cast
        (congrArg ((A.core (p.2.val q)).raw sign) (letter_label p q)))
      (hL1 _ _ a)
  have harg1 : ∀ a, (fun i => (CBase a i).value) ∈ H.domain := by
    intro a
    have : (fun i => (CBase a i).value) = y x := funext fun i => hCBase a i x
    rw [this, hyx]
    exact hU1
  let CRep (a : ℝ) (ha : a ≤ Mb) : RepresentativeAt ((core H rm).raw sign (PacketLabel.child j 0 a))
      (Eout.raw sign (PacketLabel.child j 0 a)).lift x :=
    Hilbert16.AnalyticOperations.OrdinaryData.completedRawTaylorSourceAt H sign ⟨j.val + 1, by omega⟩ (Fin.snoc 0 a) _ x (CBase a)
      (CFactor a ha) (harg1 a)
  have hCvalue : ∀ a (ha : a ∈ S) x', ((core H rm).raw sign (PacketLabel.child j 0 a)).value
      (CRep a (hSb a ha)).representative x' =
        finiteTaylorFiberCoefficient ch N H.value (y x') (fun i c => kidFun i c x') a := by
    intro a ha x'
    have hfactor : ∀ p q, ((A.core (p.2.val q)).raw sign
        ⟨⟨j.val + 1, by omega⟩, exponentCoordinates (j.val + 1) (p.1.val.get q)⟩).value
          ((CRep a (hSb a ha)).representative.factor p q) x' =
        kidFun (p.2.val q) (completedOwningScalar p q) x' := by
      intro p q
      rw [kidFun_eq _ _ (letter_mem_terms trunc (hSb a ha) p q)]
      exact congrFun (cast_valueFun (congrArg ((A.core (p.2.val q)).raw sign) (letter_label p q))
        (kidSample (p.2.val q) (completedOwningScalar p q)
          (hzc _ _ (letter_mem_terms trunc (hSb a ha) p q))).choose) x'
    have h := completedRawTaylorRepresentative_owning_value trunc (hSb a ha) hcg hgap (hSN a ha)
      (CRep a (hSb a ha)).representative H.value x' (fun i c => kidFun i c x') hfactor
    refine h.trans ?_
    congr 1
    funext i
    exact hCBase a i x'
  /- The output's transition remainder as one derivative. -/
  have hparent_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => H.value (u0 x)) V :=
    operation_smooth H.analytic hu huU
  have hchild_smooth : ∀ a ∈ S, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => finiteTaylorFiberCoefficient ch N H.value (y x) (fun i c => kidFun i c x) a) V :=
    fun a _ => fiber_smooth H.analytic ch N hy hyU hval a
  have hparent_jet : ∀ w, (Eout.raw sign ⟨j.castSucc, 0⟩).jet w z =
      complexIndependentJet w (fun x => H.value (u0 x)) x := by
    intro w
    rw [evaluation_jet_at_representative (Eout.raw sign ⟨j.castSucc, 0⟩) hzP PRep w]
    exact jet_congr isOpen_univ (fun x' _ => hPvalue x') w (mem_univ _)
  have hchild_jet : ∀ a ∈ S, ∀ w, (Eout.raw sign (PacketLabel.child j 0 a)).jet w z =
      complexIndependentJet w
        (fun x => finiteTaylorFiberCoefficient ch N H.value (y x) (fun i c => kidFun i c x) a) x := by
    intro a ha w
    rw [evaluation_jet_at_representative (Eout.raw sign (PacketLabel.child j 0 a)) (hzS a ha)
      (CRep a (hSb a ha)) w]
    exact jet_congr isOpen_univ (fun x' _ => hCvalue a ha x') w (mem_univ _)
  have hout := transitionRemainderJet_eq Eout ⟨sign, j, 0, budget⟩ S hz roomC htag hV hxV hVroom
    hparent_smooth hchild_smooth hparent_jet hchild_jet w
  rw [hout]
  /- The members' increments. -/
  have hsub_jet : ∀ i w', complexIndependentJet w' (fun x => (u0 x - y x) i) x =
      ((Emem i).raw sign ⟨j.castSucc, 0⟩).jet w' z -
        ((Emem i).raw sign (PacketLabel.child j 0 0)).jet w' z := by
    intro i w'
    rw [u0Spec i w', kidSpec i 0 (hz00 i) w']
    exact independentJet_sub_smooth hV (hu i) (hy i) w' hxV
  have hFsmooth : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (u0 x - y x) i) V :=
    fun i => (hu i).sub (hy i)
  have hGsmooth : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => weightedIncrement ch (Z x) (fun i c => kidFun i c x) i) V :=
    weightedIncrement_smooth ch hZ hval
  have hdiff_jet : ∀ i w', complexIndependentJet w' (fun x => (u0 x - y x) i -
      weightedIncrement ch (Z x) (fun i c => kidFun i c x) i) x =
        transitionRemainderJet (Emem i) ⟨sign, j, 0, Mb⟩ (insert 0 (ch i)) w' z := by
    intro i w'
    let child : ℝ → ComplexSpace (n + k) → ℂ := fun c => if c = 0 then fun x => y x i else kidFun i c
    have hchild0 : ∀ c ∈ insert 0 (ch i), ContDiffOn ℝ (⊤ : ℕ∞) (child c) V := by
      intro c hc
      by_cases h0 : c = 0
      · simp only [child, h0, if_true]
        exact hy i
      · simp only [child, h0, if_false]
        exact hval i c ((Finset.mem_insert.mp hc).resolve_left h0)
    have hchildJ : ∀ c ∈ insert 0 (ch i), ∀ w'',
        ((Emem i).raw sign (PacketLabel.child j 0 c)).jet w'' z =
          complexIndependentJet w'' (child c) x := by
      intro c hc w''
      by_cases h0 : c = 0
      · subst h0
        simp only [child, if_true]
        exact kidSpec i 0 (hz00 i) w''
      · simp only [child, h0, if_false]
        rw [kidFun_eq i c (hch i c ((Finset.mem_insert.mp hc).resolve_left h0))]
        exact kidSpec i c (hzc i c (hch i c ((Finset.mem_insert.mp hc).resolve_left h0))) w''
    have hm := transitionRemainderJet_eq_of_weights (Emem i) Eout ⟨sign, j, 0, Mb⟩ (insert 0 (ch i))
      hz (hlog i) roomC htag hV hxV hVroom (hu i) hchild0 (u0Spec i) hchildJ w'
    rw [hm]
    apply jet_congr hV _ w' hxV
    intro x' _
    have h0 : (0 : ℝ) ∉ ch i := fun h => lt_irrefl _ (hchpos i 0 h)
    simp only [Finset.sum_insert h0, child, if_true]
    unfold weightedIncrement
    rw [Finset.sum_coe_sort (ch i) (fun c => Complex.exp (-(c : ℂ) * Z x') * kidFun i c x')]
    have hrest : ∑ c ∈ ch i, Complex.exp (-(c : ℂ) * roomC.scaleValue j x') *
        (if c = 0 then fun x => y x i else kidFun i c) x' =
        ∑ c ∈ ch i, Complex.exp (-(c : ℂ) * Z x') * kidFun i c x' := by
      apply Finset.sum_congr rfl
      intro c hc
      have hc0 : c ≠ 0 := (hchpos i c hc).ne'
      rw [if_neg hc0]
    rw [hrest]
    simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul, Pi.sub_apply]
    ring
  /- The pieces of the owning estimate. -/
  have hcoeff' := hcoeff y V hV hxV hy hyU (fun i w' => (kidSpec i 0 (hz00 i) w').symm)
  have hchild' : ∀ i, ∀ c ∈ ch i, ∀ w' : List (ComplexDerivativeSlot (n + k)), w'.length ≤ r →
      ‖complexIndependentJet w' (fun x => Complex.exp (-(c : ℂ) * Z x) * kidFun i c x) x‖ ≤
        Mc * Real.exp (-(c - η) * Tsc) := by
    intro i c hc w' hw'
    refine le_of_eq_of_le ?_ (hchild i c hc w' hw')
    rw [weightedChild_jet Eout sign j c hz roomC htag hV hxV hVroom (hval i c hc) w']
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro qp _
    rw [transitionWeightJet_congr_logarithm Eout (Emem i) sign j c qp.1 z
      (fun u => (hlog i u).symm), kidFun_eq i c (hch i c hc),
      kidSpec i c (hzc i c (hch i c hc)) qp.2]
  have hroomArg : MapsTo (fun x => argument (y x) (u0 x - y x)) V (ArgumentTaylor.room H.domain) := by
    intro x' hx'
    refine ⟨?_, ?_⟩
    · rw [base_argument]
      exact hyU hx'
    · rw [base_argument, increment_argument, add_sub_cancel]
      exact huU hx'
  have hrem' := hrem (fun x => argument (y x) (u0 x - y x)) V hV hxV
    (argument_smooth hy hFsmooth) hroomArg
    (fun i w' => by
      have h : (fun x => argument (y x) (u0 x - y x) (Fin.castAdd s i)) = fun x => y x i :=
        funext fun x' => Fin.append_left (y x') (u0 x' - y x') i
      rw [h]
      exact (kidSpec i 0 (hz00 i) w').symm)
    (fun i w' => by
      have h : (fun x => argument (y x) (u0 x - y x) (Fin.natAdd s i)) =
          fun x => (u0 x - y x) i :=
        funext fun x' => Fin.append_right (y x') (u0 x' - y x') i
      rw [h]
      exact hsub_jet i w')
    w hw
  have hboundF : ∀ i, ∀ w' : List (ComplexDerivativeSlot (n + k)), w'.length ≤ r →
      ‖complexIndependentJet w' (fun x => (u0 x - y x) i) x‖ ≤ Mp := by
    intro i w' hw'
    rw [hsub_jet i w']
    exact (hF i w' hw').trans (by linarith)
  have hdiff : ∀ i, ∀ w' : List (ComplexDerivativeSlot (n + k)), w'.length ≤ r →
      ‖complexIndependentJet w' (fun x => (u0 x - y x) i -
        weightedIncrement ch (Z x) (fun i c => kidFun i c x) i) x‖ ≤ ε := by
    intro i w' hw'
    rw [hdiff_jet i w']
    exact hρ i w' hw'
  have hboundG : ∀ i, ∀ w' : List (ComplexDerivativeSlot (n + k)), w'.length ≤ r →
      ‖complexIndependentJet w' (fun x => weightedIncrement ch (Z x) (fun i c => kidFun i c x) i) x‖
        ≤ Mp := by
    intro i w' hw'
    have heq : EqOn (fun x => weightedIncrement ch (Z x) (fun i c => kidFun i c x) i)
        (fun x => (u0 x - y x) i - ((u0 x - y x) i -
          weightedIncrement ch (Z x) (fun i c => kidFun i c x) i)) V :=
      fun x' _ => by ring
    rw [jet_congr hV heq w' hxV,
      independentJet_sub_smooth hV (hFsmooth i) ((hFsmooth i).sub (hGsmooth i)) w' hxV]
    calc _ ≤ ‖complexIndependentJet w' (fun x => (u0 x - y x) i) x‖ +
          ‖complexIndependentJet w' (fun x => (u0 x - y x) i -
            weightedIncrement ch (Z x) (fun i c => kidFun i c x) i) x‖ := norm_sub_le _ _
      _ ≤ (Mp - ε) + ε := by
          refine add_le_add ?_ (hdiff i w' hw')
          rw [hsub_jet i w']
          exact hF i w' hw'
      _ = Mp := by ring
  have hpoly := norm_independentJet_polynomial_substitution N r H.value y
    (fun x => u0 x - y x) (fun x => weightedIncrement ch (Z x) (fun i c => kidFun i c x))
    hV hxV hFsmooth hGsmooth
    (fun p _ color => contDiffOn_const.mul (coordinateJet_smooth H.analytic _ hy hyU))
    hK hMp hε hcoeff' hboundF hboundG hdiff w hw
  exact owning_jet_le hV H.analytic ch N S hy hu hyU huU hZ hval hxV hK hMc hη hT hNη hcoeff'
    hchild' hhigh w hw hrem' hpoly

#print axioms owning_transition_at

end Hilbert16.CleanRoom.PositiveAnalytic
