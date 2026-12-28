import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.DerivativeCenter.DerivativeCoordinate
import Hilbert16.Blueprint.Elimination.DerivativeCenter.LastOrdinary
import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.Comap
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.CompAnchoredMap
import Hilbert16.Blueprint.Elimination.Normalization.ZeroIff
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.ExactZeroChartOrEventuallyNe
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.GermZeroOfValueZeroN0
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.OfIsZero
import Hilbert16.Blueprint.Elimination.Normalization.ExistsRetainedAnchors
import Hilbert16.Blueprint.Elimination.Normalization.LeadingNormalization
import Hilbert16.Blueprint.Elimination.Normalization.OrdinaryLimitZeroOfAnchorsZero
import Hilbert16.Blueprint.Elimination.Normalization.RetainsAnchors
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.Normalization.Trans
import Hilbert16.Blueprint.Elimination.Normalization.TransportWitness
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.RetestableDerivativeCoordinate
import Hilbert16.Blueprint.Elimination.SourceData
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketLateralCentralFormula
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.SourceCapabilities
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacketTuple
import Hilbert16.Blueprint.FlagCalculus.Symbols.PacketFixedMonomialMultiplication
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Elimination.FlagRefinement
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe
/-! # Actual real fields from constructed packet cores -/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped BigOperators

/-- A constructed core whose actual real values are real gives an actual
real field, with its original full packet data and analytic function.
Source: 04-calculus.tex:95–109; 05-elimination.tex:43–67. -/
def RealPacketField.ofCore {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b) (D : PacketData C)
    (real : ∀ x ∈ C.realDomain, (C.realFunction x).im = 0) : RealPacketField Tag F n b where
  core := C
  data := D
  path_supply := D.pathSupply
  value := fun x => (C.realFunction x).re
  analytic := by
    intro x hx
    exact (Complex.reCLM.analyticAt _).comp (C.realFunction_analytic x hx)
  actual := by
    intro x hx
    rw [C.realFunction_identity]
    apply Complex.ext <;> simp [real x hx]

/-- The real field computes the very same given real formula on its
original admitted domain. No additional analyticity proof for that
formula is needed when forming the field from its actual core. -/
theorem RealPacketField.ofCore_value {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {D : PacketData C}
    {real : ∀ x ∈ C.realDomain, (C.realFunction x).im = 0}
    {f : Space (n + k) → ℝ} (actual : ∀ x ∈ C.realDomain, C.realFunction x = (f x : ℂ))
    {x : Space (n + k)} (hx : x ∈ C.realDomain) :
    (RealPacketField.ofCore C D real).value x = f x := by
  exact congrArg Complex.re (actual x hx)

/-- The original source capabilities retain their exact core and data
when the real-valued packet is exposed as an actual real field. -/
def RealPacketField.ofCore_source {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {D : PacketData C}
    (real : ∀ x ∈ C.realDomain, (C.realFunction x).im = 0)
    (source : PacketSourceCapabilities C D) :
    PacketSourceCapabilities (RealPacketField.ofCore C D real).core
      (RealPacketField.ofCore C D real).data := source

/-- The field's current scales are the original actual analytic scale
functions of the same packet core. -/
theorem RealPacketField.scale_eq_realScale {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b)
    {x : Space (n + k)} (hx : x ∈ P.core.realDomain) (i : Fin m) :
    P.scale x i = P.core.realScaleFunction x i := by
  simp only [RealPacketField.scale, dif_pos hx]
  exact (P.core.realScale_identity x hx i).symm

private theorem rep_value_eq_of_eq_RealPacketConstructors {Tag : Type} {d : ℕ}
    {g₁ g₂ : LiftedFunction Tag d} (hg : g₁ = g₂)
    {l₁ l₂ : Tag} (hl : l₁ = l₂) {x : ComplexSpace d}
    (r₁ : RepresentativeAt g₁ l₁ x) (r₂ : RepresentativeAt g₂ l₂ x) :
    r₁.value = r₂.value := by
  subst hg; subst hl
  exact g₁.overlap r₁.representative r₂.representative
    (r₁.same_lift.trans r₂.same_lift.symm) ⟨r₁.contains, r₂.contains⟩

/-- Multiplying a real packet field by a fixed real exponential monomial using
given monomial and polynomial packets (`MonomialPacket`, `PolynomialPacket`)
produces a real packet field sharing its packet flag, retaining any regime
witness, computing the multiplied real value, and preserving vanishing formal
data. -/
theorem RealPacketField.exists_monomial_mul_of_packets {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b)
    (A : PacketRegimeWitness P.core) (γ : Space m)
    (M : MonomialPacket P.core γ)
    (Poly : PolynomialPacket (monomialPacketTuple P.core P.data P.path_supply M)
      (.mul (.input 0) (.input 1)))
    (hformal : ∀ sign, (Poly.core.tree.array sign).toHahnSeries =
      (P.core.tree.array sign).toHahnSeries * (M.core.tree.array sign).toHahnSeries) :
    ∃ Q : RealPacketField Tag F n b,
      SamePacketFlag P Q ∧
      (∀ᶠ q in atTop, A.point q ∈ Q.core.realDomain) ∧
      (∀ x ∈ Q.core.realDomain,
        Q.value x = P.value x * Real.exp (-∑ i, γ i * P.scale x i)) ∧
      (P.core.tree.array.IsZero → Q.core.tree.array.IsZero) ∧
      Nonempty (PreparedPacketEvaluationMap P.core Q.core) := by
  have hval : ∀ x ∈ Poly.core.realDomain,
      Poly.core.realFunction x =
        ((P.value x * Real.exp (-∑ i, γ i * P.scale x i) : ℝ) : ℂ) := by
    intro x hx
    have hx0 : x ∈ P.core.realDomain := Poly.actual.input_room 0 hx
    have hx1 : x ∈ M.core.realDomain := Poly.actual.input_room 1 hx
    have hxM : x ∈ P.core.realDomain := M.actual.restriction.real_subset hx1
    rw [← Poly.core.realFunction_identity x hx, Poly.actual.real_identity x hx]
    change (P.core.realCentral x hx0).value * (M.core.realCentral x hx1).value = _
    rw [P.actual x hx0, M.real_identity x hx1]
    have hlog : ∀ i : Fin m,
        Complex.exp (P.core.realLogarithm x hxM i).value = (P.scale x i : ℂ) := by
      intro i
      have him := P.core.real_logarithm_values x hxM i
      have hre : (P.core.realLogarithm x hxM i).value =
          (((P.core.realLogarithm x hxM i).value.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [him]
      rw [hre, ← Complex.ofReal_exp]
      simp only [RealPacketField.scale, dif_pos hxM]
    simp_rw [hlog, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    exact (Complex.ofReal_mul _ _).symm
  have hreal : ∀ x ∈ Poly.core.realDomain, (Poly.core.realFunction x).im = 0 := by
    intro x hx
    rw [hval x hx]
    exact Complex.ofReal_im _
  let Q := RealPacketField.ofCore Poly.core Poly.data hreal
  have hflag : SamePacketFlag P Q := {
    ordinary_subset := by
      intro t ht
      have hfree0 : (fun j => A.point 0 (Fin.natAdd n j)) ∈ P.core.freeDomain :=
        ((P.core.real_domain_product _).mp (A.admissible 0)).2
      let x : Space (n + k) := Fin.append t (fun j => A.point 0 (Fin.natAdd n j))
      have hxQ : x ∈ Poly.core.realDomain := by
        apply (Poly.core.real_domain_product x).mpr
        refine ⟨?_, ?_⟩
        · simp only [x, Fin.append_left]
          exact ht
        · rw [Poly.free_domain]
          simp only [x, Fin.append_right]
          exact hfree0
      have hxP : x ∈ P.core.realDomain := Poly.actual.restriction.real_subset hxQ
      simpa [x] using ((P.core.real_domain_product x).mp hxP).1
    free_eq := Poly.free_domain
    domain_subset := Poly.actual.restriction.real_subset
    background_atlas := Poly.actual.restriction.backgroundAtlas
    background := Poly.actual.restriction.background
    logarithm := Poly.actual.restriction.logarithm
    lift := fun x _ => congrFun Poly.actual.restriction.lift x
    scale := by
      intro x hx
      funext i
      have hxP : x ∈ P.core.realDomain := Poly.actual.restriction.real_subset hx
      simp only [RealPacketField.scale, dif_pos hx, dif_pos hxP]
      have hfb : Poly.core.firstBand = P.core.firstBand :=
        Fin.ext (Poly.core.firstBand_zero.trans P.core.firstBand_zero.symm)
      have hlogEq : Poly.core.logarithm true Poly.core.firstBand i =
          P.core.logarithm true P.core.firstBand i := by
        rw [Poly.actual.restriction.logarithm, hfb]
      have hrep := rep_value_eq_of_eq_RealPacketConstructors hlogEq
        (congrFun Poly.actual.restriction.lift x)
        (Poly.core.realLogarithm x hx i) (P.core.realLogarithm x hxP i)
      exact congrArg (fun z : ℂ => Real.exp z.re) hrep }
  refine ⟨Q, hflag, hflag.retains_anchors A, ?_, ?_, ⟨Poly.evaluationMap⟩⟩
  · intro x hx
    exact RealPacketField.ofCore_value hval hx
  · intro hzero sign ν
    have hP0 : (P.core.tree.array sign).toHahnSeries = 0 := by
      apply HahnSeries.ext
      funext μ
      exact hzero sign μ
    have hQ0 : (Poly.core.tree.array sign).toHahnSeries = 0 := by
      rw [hformal sign, hP0, zero_mul]
    exact congrArg (fun s => s.coeff ν) hQ0

/-- `RealPacketField.exists_monomial_mul` with the evaluation map from `P` to the product: the
map of the polynomial packet that multiplies `P` by the monomial packet.
Source: `04-calculus.tex:188–205,245–313,315–354`; `05-elimination.tex:687–705`. -/
theorem RealPacketField.exists_monomial_mul_map {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b)
    (A : PacketRegimeWitness P.core) (γ : Space m) :
    ∃ Q : RealPacketField Tag F n b,
      SamePacketFlag P Q ∧
      (∀ᶠ q in atTop, A.point q ∈ Q.core.realDomain) ∧
      (∀ x ∈ Q.core.realDomain,
        Q.value x = P.value x * Real.exp (-∑ i, γ i * P.scale x i)) ∧
      (P.core.tree.array.IsZero → Q.core.tree.array.IsZero) ∧
      Nonempty (PreparedPacketEvaluationMap P.core Q.core) := by
  obtain ⟨M, Poly, hformal⟩ :=
    packet_fixed_monomial_multiplication P.core P.data P.path_supply γ
  exact P.exists_monomial_mul_of_packets A γ M Poly hformal

/-- Multiplying any real packet field by a fixed real exponential monomial
(`packet_fixed_monomial_multiplication`) produces a real packet field sharing
its packet flag, retaining any regime witness, computing the multiplied real
value, and preserving vanishing formal data.
Source: `04-calculus.tex:188–205,315–354`; `05-elimination.tex:687–705`. -/
theorem RealPacketField.exists_monomial_mul {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b)
    (A : PacketRegimeWitness P.core) (γ : Space m) :
    ∃ Q : RealPacketField Tag F n b,
      SamePacketFlag P Q ∧
      (∀ᶠ q in atTop, A.point q ∈ Q.core.realDomain) ∧
      (∀ x ∈ Q.core.realDomain,
        Q.value x = P.value x * Real.exp (-∑ i, γ i * P.scale x i)) ∧
      (P.core.tree.array.IsZero → Q.core.tree.array.IsZero) := by
  obtain ⟨Q, h1, h2, h3, h4, -⟩ := P.exists_monomial_mul_map A γ
  exact ⟨Q, h1, h2, h3, h4⟩

/-- Given any leading normalization `N : LeadingNormalization P` and any
anchored packet map `chart : AnchoredPacketMap N.normalized A' E`, multiplying
`E` by the pushed-forward leading monomial `N.exponent` along `chart.oldNode`
constructs a field `Q` sharing `E`'s packet flag, retaining `chart.anchors`,
evaluating to `P.value ∘ chart.map` on `Q.core.realDomain`, and preserving
vanishing formal data (`E.core.tree.array.IsZero → Q.core.tree.array.IsZero`).
Source: `04-calculus.tex:188–205`; `05-elimination.tex:687–705`. -/
theorem LeadingNormalization.exists_scaled_chart_field {Tag : Type} {m k n : ℕ}
    {F : FlagSignature m k} {b : Space n} {P : RealPacketField Tag F n b}
    (N : LeadingNormalization P) {A' : PacketRegimeWitness N.normalized.core}
    {Tag' : Type} {m' k' n' : ℕ} {F' : FlagSignature m' k'} {b' : Space n'}
    {E : RealPacketField Tag' F' n' b'} (chart : AnchoredPacketMap N.normalized A' E) :
    ∃ Q : RealPacketField Tag' F' n' b',
      SamePacketFlag E Q ∧
      (∀ᶠ q in atTop, chart.anchors.point q ∈ Q.core.realDomain) ∧
      (∀ x ∈ Q.core.realDomain, Q.value x = P.value (chart.map x)) ∧
      (E.core.tree.array.IsZero → Q.core.tree.array.IsZero) := by
  classical
  let γ : Space m' :=
    fun j => ∑ i : Fin m, if chart.oldNode i = j then exponentCoordinates m N.exponent i else 0
  have hreindex : ∀ s : Space m',
      (∑ j, γ j * s j) = ∑ i, exponentCoordinates m N.exponent i * s (chart.oldNode i) := by
    intro s
    simp only [γ, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  obtain ⟨Q, hflag, hcov, hval, hzero⟩ := E.exists_monomial_mul chart.anchors γ
  refine ⟨Q, hflag, hcov, ?_, hzero⟩
  intro x hx
  have hxE : x ∈ E.core.realDomain := hflag.domain_subset hx
  have hxN : chart.map x ∈ N.normalized.core.realDomain := chart.admissible x hxE
  have hsum : (∑ j, γ j * E.scale x j) =
      ∑ i, exponentCoordinates m N.exponent i * P.scale (chart.map x) i := by
    rw [hreindex]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [chart.current_scale x hxE i, congrFun (N.flag.scale (chart.map x) hxN) i]
  rw [hval x hx, chart.actual_pullback x hxE, N.factorization (chart.map x) hxN,
    RealPacketField.monomial, hsum, mul_comm]

private def SamePacketFlag.liftWitness {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n}
    {P Q : RealPacketField Tag F n b} (hflag : SamePacketFlag P Q)
    (A_Q : PacketRegimeWitness Q.core) : PacketRegimeWitness P.core where
  point := A_Q.point
  admissible q := hflag.domain_subset (A_Q.admissible q)
  ordinary_converges := A_Q.ordinary_converges
  flag := A_Q.flag
  flag_saturated := A_Q.flag_saturated
  flag_scale q i := by
    change A_Q.flag.scale q i =
      Real.exp (P.core.realLogarithm (A_Q.point q) (hflag.domain_subset (A_Q.admissible q)) i).value.re
    have hfb : P.core.firstBand = Q.core.firstBand :=
      Fin.ext (P.core.firstBand_zero.trans Q.core.firstBand_zero.symm)
    have hgg : P.core.logarithm true P.core.firstBand i =
        Q.core.logarithm true Q.core.firstBand i := by
      rw [hflag.logarithm, hfb]
    have hagree := rep_value_eq_of_eq_RealPacketConstructors hgg (hflag.lift (A_Q.point q) (A_Q.admissible q)).symm
      (P.core.realLogarithm (A_Q.point q) (hflag.domain_subset (A_Q.admissible q)) i)
      (Q.core.realLogarithm (A_Q.point q) (A_Q.admissible q) i)
    rw [A_Q.flag_scale q i, hagree]
  flag_background q i := by
    change A_Q.flag.background q i =
      (P.core.realBackground (A_Q.point q) (hflag.domain_subset (A_Q.admissible q)) i).value.re
    have hfb : P.core.firstBand = Q.core.firstBand :=
      Fin.ext (P.core.firstBand_zero.trans Q.core.firstBand_zero.symm)
    have hgg : P.core.background true P.core.firstBand i =
        Q.core.background true Q.core.firstBand i := by
      rw [hflag.background, hfb]
    have hagree := rep_value_eq_of_eq_RealPacketConstructors hgg (hflag.lift (A_Q.point q) (A_Q.admissible q)).symm
      (P.core.realBackground (A_Q.point q) (hflag.domain_subset (A_Q.admissible q)) i)
      (Q.core.realBackground (A_Q.point q) (A_Q.admissible q) i)
    rw [A_Q.flag_background q i, hagree]

/-- Multiplying a field `P` with vanishing formal data (`P.core.tree.array.IsZero`)
and `FieldRetestable P A` by any fixed exponential monomial `γ` produces a positive
field `Q` sharing `P`'s packet flag, with vanishing formal data (`Q.core.tree.array.IsZero`),
computing `P.value x * Real.exp (-∑ i, γ i * P.scale x i)`, and retaining
`FieldRetestable Q (hflag.transportWitness A sub hsub hcov)` on any covered
strictly increasing subsequence `sub`.
Source: `04-calculus.tex:188–205`; `05-elimination.tex:687–705,1038–1051`. -/
theorem RealPacketField.exists_retestable_monomial_mul {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b)
    (A : PacketRegimeWitness P.core) (hzero : P.core.tree.array.IsZero)
    (hretest : FieldRetestable P A) (γ : Space m) :
    ∃ (Q : RealPacketField Tag F n b) (hflag : SamePacketFlag P Q),
      Q.Positive ∧
      Q.core.tree.array.IsZero ∧
      (∀ᶠ q in atTop, A.point q ∈ Q.core.realDomain) ∧
      (∀ x ∈ Q.core.realDomain,
        Q.value x = P.value x * Real.exp (-∑ i, γ i * P.scale x i)) ∧
      ∀ (sub : ℕ → ℕ) (hsub : StrictMono sub)
        (hcov : ∀ q, A.point (sub q) ∈ Q.core.realDomain),
        FieldRetestable Q (hflag.transportWitness A sub hsub hcov) := by
  classical
  obtain ⟨Q, hflag, hcovA, hval, hzeroImp⟩ := P.exists_monomial_mul A γ
  have hzeroQ : Q.core.tree.array.IsZero := hzeroImp hzero
  have hposQ : Q.Positive := fun sign ν _ => hzeroQ sign ν
  refine ⟨Q, hflag, hposQ, hzeroQ, hcovA, hval, ?_⟩
  intro sub hsub hcov
  refine FieldRetestable.coind
    (Inv := fun {Tag' m' n' k' F' b'} Q' A' =>
      ∃ (P' : RealPacketField Tag' F' n' b') (A_P' : PacketRegimeWitness P'.core)
        (hflag' : SamePacketFlag P' Q') (γ' : Space m') (sub' : ℕ → ℕ),
        StrictMono sub' ∧
        (∀ q, A'.point q = A_P'.point (sub' q)) ∧
        P'.core.tree.array.IsZero ∧
        Q'.core.tree.array.IsZero ∧
        FieldRetestable P' A_P' ∧
        (∀ x ∈ Q'.core.realDomain,
          Q'.value x = P'.value x * Real.exp (-∑ i, γ' i * P'.scale x i)))
    ?_ ⟨P, A, hflag, γ, sub, hsub, fun _ => rfl, hzero, hzeroQ, hretest, hval⟩
  intro Tag' m' n' k' F' b' Q' A' hInv R
  obtain ⟨P', A_P', hflag', γ₀, sub', hsub', hpt', hzeroP', hzeroQ', hretP', hval'⟩ := hInv
  let R_P : PassiveFieldRetestInput P' A_P' := R.ofSamePacketFlag hflag' hsub' hpt'
  obtain ⟨T_P, hT_P⟩ := hretP'.passive R_P
  have hzeroT : T_P.field.core.tree.array.IsZero := T_P.preserves_zero hzeroP'
  let γ' : Space R_P.scaleCount :=
    fun j => ∑ i : Fin m', if R_P.oldNode i = j then γ₀ i else 0
  have hreindex : ∀ s : Space R_P.scaleCount,
      (∑ j, γ' j * s j) = ∑ i, γ₀ i * s (R_P.oldNode i) := by
    intro s
    simp only [γ', Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  obtain ⟨Fld, hFflag, _, hFval, hFzero, ⟨hFmap⟩⟩ :=
    T_P.field.exists_monomial_mul_map T_P.field.data.regime γ'
  have hflagCtx : SamePacketFlag R.context Fld := T_P.flag.trans hFflag
  have hcovFld : ∀ᶠ q in atTop, R.anchors.point q ∈ Fld.core.realDomain :=
    hflagCtx.retains_anchors R.anchors
  have hactualFld : ∀ x ∈ Fld.core.realDomain, Fld.value x = Q'.value (R.map x) := by
    intro x hx
    have hxT : x ∈ T_P.field.core.realDomain := hFflag.domain_subset hx
    have hxC : x ∈ R.context.core.realDomain := T_P.flag.domain_subset hxT
    have hmapQ : R.map x ∈ Q'.core.realDomain := R.source_room x hxC
    have hsum : (∑ j, γ' j * T_P.field.scale x j) =
        ∑ i, γ₀ i * P'.scale (R.map x) i := by
      rw [hreindex]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [congrFun (T_P.flag.scale x hxT) (R_P.oldNode i),
        ← R_P.current_scales x hxC i]
      rfl
    rw [hFval x hx, T_P.actual x hxT, hsum]
    exact (hval' (R.map x) hmapQ).symm
  refine ⟨FieldRetest.of_isZero hzeroQ' R.toFieldRetestInput Fld hflagCtx hcovFld hactualFld
    (hFzero hzeroT) (T_P.evaluationMap.comp hFmap.toLoose
      (PreparationReadsWords.of_controlsSame hFmap.controlsSame)), ?_⟩
  intro A_Fld
  exact ⟨T_P.field, SamePacketFlag.liftWitness hFflag A_Fld, hFflag, γ', id,
    strictMono_id, fun _ => rfl, hzeroT, hFzero hzeroT,
    hT_P (SamePacketFlag.liftWitness hFflag A_Fld), hFval⟩

/-- Any `ExactZeroChart` of the leading-normalized field `N.normalized`
(at a subsequence witness `A'` with `A'.point q = A.point (sub q)`) lifts
directly to `Nonempty (ExactZeroChart P A)` via `exists_monomial_mul`.
Source: `04-calculus.tex:188–205`; `05-elimination.tex:687–705`. -/
theorem LeadingNormalization.exactZeroChart_of_normalized {Tag : Type} {m k n : ℕ}
    {F : FlagSignature m k} {b : Space n} {P : RealPacketField Tag F n b}
    (N : LeadingNormalization P) {A : PacketRegimeWitness P.core}
    {A' : PacketRegimeWitness N.normalized.core}
    {sub : ℕ → ℕ} (hsub : StrictMono sub)
    (hpt : ∀ q, A'.point q = A.point (sub q))
    (E : ExactZeroChart N.normalized A') :
    Nonempty (ExactZeroChart P A) := by
  classical
  let γ : Space E.scaleCount :=
    fun j => ∑ i : Fin m,
      if E.chart.oldNode i = j then exponentCoordinates m N.exponent i else 0
  have hreindex : ∀ s : Space E.scaleCount,
      (∑ j, γ j * s j) = ∑ i, exponentCoordinates m N.exponent i * s (E.chart.oldNode i) := by
    intro s
    simp only [γ, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  obtain ⟨Q, hflag, hcovA, hval, hzeroImp⟩ :=
    E.field.exists_monomial_mul E.chart.anchors γ
  have hzeroQ : Q.core.tree.array.IsZero := hzeroImp E.zero_data
  have hposQ : Q.Positive := fun sign ν _ => hzeroQ sign ν
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hcovA
  let wsub : ℕ → ℕ := fun q => q + N₀
  have hwsub : StrictMono wsub := fun _ _ h => Nat.add_lt_add_right h N₀
  have hcov : ∀ q, E.chart.anchors.point (wsub q) ∈ Q.core.realDomain :=
    fun q => hN₀ (q + N₀) (Nat.le_add_left N₀ q)
  refine ⟨{
    Tag := E.Tag
    scaleCount := E.scaleCount
    freeCount := E.freeCount
    ordinaryCount := E.ordinaryCount
    signature := E.signature
    point := E.point
    field := Q
    positive := hposQ
    chart := {
      map := E.chart.map
      analytic := E.chart.analytic.mono hflag.domain_subset
      admissible := fun x hx =>
        N.flag.domain_subset (E.chart.admissible x (hflag.domain_subset hx))
      actual_pullback := fun x hx => by
        have hxE : x ∈ E.field.core.realDomain := hflag.domain_subset hx
        have hxN : E.chart.map x ∈ N.normalized.core.realDomain :=
          E.chart.admissible x hxE
        have hsum : (∑ j, γ j * E.field.scale x j) =
            ∑ i, exponentCoordinates m N.exponent i * P.scale (E.chart.map x) i := by
          rw [hreindex]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [E.chart.current_scale x hxE i,
            congrFun (N.flag.scale (E.chart.map x) hxN) i]
        rw [hval x hx, E.chart.actual_pullback x hxE,
          N.factorization (E.chart.map x) hxN,
          RealPacketField.monomial, hsum, mul_comm]
      oldNode := E.chart.oldNode
      oldFree := E.chart.oldFree
      free_node := E.chart.free_node
      free_input := fun x hx j =>
        E.chart.free_input x (hflag.domain_subset hx) j
      current_scale := fun x hx i => by
        have hxE : x ∈ E.field.core.realDomain := hflag.domain_subset hx
        have hxN : E.chart.map x ∈ N.normalized.core.realDomain :=
          E.chart.admissible x hxE
        rw [congrFun (hflag.scale x hx) (E.chart.oldNode i),
          E.chart.current_scale x hxE i,
          congrFun (N.flag.scale (E.chart.map x) hxN) i]
      anchors := hflag.transportWitness E.chart.anchors wsub hwsub hcov
      subsequence := fun q => sub (E.chart.subsequence (wsub q))
      strictMono := hsub.comp (E.chart.strictMono.comp hwsub)
      exact_hit := fun q => by
        change E.chart.map (E.chart.anchors.point (wsub q)) =
          A.point (sub (E.chart.subsequence (wsub q)))
        rw [E.chart.exact_hit (wsub q), hpt] }
    ordinary_le := E.ordinary_le
    zero_data := hzeroQ }⟩

/-- When `N.exponent = 0`, the identity inclusion from `N.normalized` to `P`
is an `AnchoredPacketMap P A N.normalized` along any retained subsequence
`A'.point q = A.point (sub q)`, requiring no monomial multiplication package.
Source: `05-elimination.tex:687–705`. -/
def LeadingNormalization.anchoredMap_of_exponent_zero {Tag : Type} {m k n : ℕ}
    {F : FlagSignature m k} {b : Space n} {P : RealPacketField Tag F n b}
    (N : LeadingNormalization P) (hexp : N.exponent = 0)
    {A : PacketRegimeWitness P.core}
    (A' : PacketRegimeWitness N.normalized.core)
    (sub : ℕ → ℕ) (hsub : StrictMono sub)
    (hpt : ∀ q, A'.point q = A.point (sub q)) :
    AnchoredPacketMap P A N.normalized where
  map x := x
  analytic := analyticOnNhd_id
  admissible x hx := N.flag.domain_subset hx
  actual_pullback x hx := by
    have hfac := N.factorization x hx
    have h0 : exponentCoordinates m N.exponent = 0 := by
      rw [hexp]
      clear *-
      induction m with
      | zero => exact Subsingleton.elim _ _
      | succ m ih =>
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · rfl
        · exact congrFun ih j
    have hmon : P.monomial N.exponent x = 1 := by
      simp [RealPacketField.monomial, h0]
    rw [hmon, one_mul] at hfac
    exact hfac.symm
  oldNode := (OrderIso.refl _).toOrderEmbedding
  oldFree := (Equiv.refl _).toEmbedding
  free_node _ := rfl
  free_input _ _ _ := rfl
  current_scale x hx i := congrFun (N.flag.scale x hx) i
  anchors := A'
  subsequence := sub
  strictMono := hsub
  exact_hit q := hpt q

/-- When `N.exponent = 0`, any `ExactZeroChart N.normalized A'` along a retained
subsequence `A'.point q = A.point (sub q)` lifts immediately to an
`ExactZeroChart P A` without invoking `packet_fixed_monomial_multiplication`.
Source: `05-elimination.tex:687–705`. -/
def LeadingNormalization.exactZeroChart_of_exponent_zero {Tag : Type} {m k n : ℕ}
    {F : FlagSignature m k} {b : Space n} {P : RealPacketField Tag F n b}
    (N : LeadingNormalization P) (hexp : N.exponent = 0)
    {A : PacketRegimeWitness P.core}
    (A' : PacketRegimeWitness N.normalized.core)
    (sub : ℕ → ℕ) (hsub : StrictMono sub)
    (hpt : ∀ q, A'.point q = A.point (sub q))
    (E : ExactZeroChart N.normalized A') :
    ExactZeroChart P A :=
  ExactZeroChart.comp_anchoredMap
    (N.anchoredMap_of_exponent_zero hexp A' sub hsub hpt) (Nat.le_refl n) E

/-- At fixed ordinary dimension `n + 1`, strong induction on `C.precedingOrder`
combined with `DerivativeCoordinate.exactZeroChart_or_eventually_ne` closes
every derivative coordinate `C : DerivativeCoordinate P limit A` from:
1. the lower-dimension induction hypothesis `IH_dim` on dimension `n`, and
2. the visible-branch provider `vis`, which receives both `IH_dim` and the
   smaller-directional-order induction hypothesis `IH_ord` (without requiring
   eventual width nonvanishing on the smaller-order coordinate).
Source: `05-elimination.tex:687–816`. -/
theorem DerivativeCoordinate.exactZeroChart_of_visible_and_order
    {n : ℕ}
    (IH_dim : ∀ {Tag' : Type} {m' k' n' : ℕ} {F' : FlagSignature m' k'} {b' : Space n'},
      n' ≤ n → ∀ (Q : RealPacketField Tag' F' n' b'), Q.Positive →
      ∀ (A_Q : PacketRegimeWitness Q.core), EliminationSource Q A_Q →
      (∀ q, Q.value (A_Q.point q) = 0) →
      Nonempty (ExactZeroChart Q A_Q))
    (hcenter : ∀ {Tag' : Type} {m' k' n' : ℕ} {F' : FlagSignature m' k'} {b' : Space (n' + 1)}
      (P' : RealPacketField Tag' F' (n' + 1) b') (limit' : OrdinaryPacketLimit P')
      (A' : PacketRegimeWitness P'.core) (C' : DerivativeCoordinate P' limit' A')
      (wsub : ℕ → ℕ) (hwsub : StrictMono wsub),
      (∀ q, C'.center.value ((C'.centerAnchors.comap wsub hwsub).point q) = 0) →
      C'.RetestableRecipe →
      EliminationSource P' A' → EliminationSource C'.center (C'.centerAnchors.comap wsub hwsub))
    (vis : ∀ {Tag' : Type} {m' k' : ℕ} {F' : FlagSignature m' k'} {b' : Space (n + 1)}
      (P' : RealPacketField Tag' F' (n + 1) b'), P'.Positive →
      ∀ (limit' : OrdinaryPacketLimit P') (A' : PacketRegimeWitness P'.core),
      EliminationSource P' A' → (∀ q, P'.value (A'.point q) = 0) →
      ∀ (C' : DerivativeCoordinate P' limit' A'), C'.RetestableRecipe →
      (∀ᶠ q in atTop,
        lastOrdinary (C'.anchors.point (C'.centerSubsequence q)) ≠ 0) →
      (∀ {Tag'' : Type} {m'' k'' : ℕ} {F'' : FlagSignature m'' k''} {b'' : Space (n + 1)}
        (Q : RealPacketField Tag'' F'' (n + 1) b''), Q.Positive →
        ∀ (limitQ : OrdinaryPacketLimit Q) (A_Q : PacketRegimeWitness Q.core),
        EliminationSource Q A_Q → (∀ q, Q.value (A_Q.point q) = 0) →
        ∀ (C_Q : DerivativeCoordinate Q limitQ A_Q), C_Q.RetestableRecipe →
        C_Q.precedingOrder < C'.precedingOrder →
        Nonempty (ExactZeroChart Q A_Q)) →
      Nonempty (ExactZeroChart P' A'))
    {Tag : Type} {m k : ℕ} {F : FlagSignature m k} {b : Space (n + 1)}
    (P : RealPacketField Tag F (n + 1) b) (hpos : P.Positive)
    (limit : OrdinaryPacketLimit P) (A : PacketRegimeWitness P.core)
    (source : EliminationSource P A)
    (hzero : ∀ q, P.value (A.point q) = 0)
    (C : DerivativeCoordinate P limit A) (hC : C.RetestableRecipe) :
    Nonempty (ExactZeroChart P A) := by
  suffices hord : ∀ (ord : ℕ)
      {Tag : Type} {m k : ℕ} {F : FlagSignature m k} {b : Space (n + 1)}
      (P : RealPacketField Tag F (n + 1) b), P.Positive →
      ∀ (limit : OrdinaryPacketLimit P) (A : PacketRegimeWitness P.core),
      EliminationSource P A → (∀ q, P.value (A.point q) = 0) →
      ∀ (C : DerivativeCoordinate P limit A), C.RetestableRecipe → C.precedingOrder = ord →
      Nonempty (ExactZeroChart P A) by
    exact hord C.precedingOrder P hpos limit A source hzero C hC rfl
  intro ord
  induction ord using Nat.strong_induction_on with
  | h ord ih_ord =>
    intro Tag m k F b P hpos limit A source hzero C hC hord_eq
    rcases C.exactZeroChart_or_eventually_ne hzero
      (fun wsub hwsub _ hzc =>
        IH_dim (Nat.le_refl n) C.center C.center_positive
          (C.centerAnchors.comap wsub hwsub) (hcenter P limit A C wsub hwsub hzc hC source) hzc)
      with h | hne
    · exact h
    · exact vis P hpos limit A source hzero C hC hne
        (fun Q hposQ limitQ A_Q hsQ hzeroQ C_Q hC_Q hlt =>
          ih_ord C_Q.precedingOrder (hord_eq ▸ hlt) Q hposQ limitQ A_Q hsQ hzeroQ C_Q hC_Q rfl)

#print axioms RealPacketField.ofCore
#print axioms RealPacketField.ofCore_value
#print axioms RealPacketField.ofCore_source
#print axioms RealPacketField.scale_eq_realScale
#print axioms RealPacketField.exists_monomial_mul_of_packets
#print axioms RealPacketField.exists_monomial_mul_map
#print axioms RealPacketField.exists_monomial_mul
#print axioms LeadingNormalization.exists_scaled_chart_field
#print axioms RealPacketField.exists_retestable_monomial_mul
#print axioms LeadingNormalization.exactZeroChart_of_normalized
#print axioms LeadingNormalization.anchoredMap_of_exponent_zero
#print axioms LeadingNormalization.exactZeroChart_of_exponent_zero
#print axioms DerivativeCoordinate.exactZeroChart_of_visible_and_order
end Hilbert16.Blueprint.Elimination
