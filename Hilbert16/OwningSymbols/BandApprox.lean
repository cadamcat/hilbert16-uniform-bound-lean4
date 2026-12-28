import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.JetBoundDef
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
/-!
# Band approximations on the owning fringes

On the owning fringe of band `i` an actual band function `g` is approximated by a
band series `s` when, for every cutoff `c` up to a fixed maximal cutoff, the
difference between `g` and the finite sum of `W_i^a` times the coefficients with
`a < c` has all jets of order at most `N` bounded by `K exp(-(c - η) Re Z_{i,i})`,
with one prefactor and one threshold along the family. The coefficients are read
on representatives at the lift of band `i + 1` and grow at most like
`exp(η Re Z_{i,i})`. The loss `η` is fixed in advance; sums keep it and products
add the losses of the factors. A series is complete in representatives when every
coefficient outside its support has representatives at every lift and point.
Source: 03-separation.tex:132–147; 04-calculus.tex:101–109,141–158,245–313,356–390.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

namespace TailSeries

variable {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}

open Classical in
/-- The exponents of the support below a cutoff. -/
def terms (s : TailSeries C D i hi) (c : ℝ) : Finset ℝ :=
  (s.left_finite c).toFinset.filter (· < c)

theorem mem_terms (s : TailSeries C D i hi) (c a : ℝ) :
    a ∈ s.terms c ↔ a ∈ s.support ∧ a < c := by
  classical
  unfold terms
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_Iic]
  constructor
  · rintro ⟨⟨h, _⟩, hc⟩
    exact ⟨h, hc⟩
  · rintro ⟨h, hc⟩
    exact ⟨⟨h, hc.le⟩, hc⟩

/-- Every coefficient outside the support has representatives at every lift and
point (it is a globally defined zero function). -/
def RepComplete (s : TailSeries C D i hi) : Prop :=
  ∀ a, a ∉ s.support → ∀ sign (t : Tag) (x : ComplexSpace (n + k)),
    Nonempty (RepresentativeAt ((s.coef a).fn sign) t x)

/-- The number of powers of a series of positive order needed below a cutoff `c`: the
powers are small of order `min c δ`, `δ` the chosen lower bound of the support. -/
def expTerms (s : TailSeries C D i hi) (hs : s.Positive) (c : ℝ) : ℕ :=
  ⌊c / min c (s.exists_lower hs).choose⌋₊ + 1

/-- The number of geometric terms that pay a growth exponent `L` below a cutoff `c`. -/
def solveTerms (s : TailSeries C D i hi) (hs : s.Positive) (L c : ℝ) : ℕ :=
  ⌊(c + L) / min c (s.exists_lower hs).choose⌋₊ + 1

end TailSeries

open Classical in
/-- The value function of a chosen representative at a lift containing a point
(zero when there is none). -/
def repValue {d : ℕ} (f : LiftedFunction Tag d) (t : Tag) (x : ComplexSpace d) :
    ComplexSpace d → ℂ :=
  if h : Nonempty (RepresentativeAt f t x) then f.value h.some.representative else fun _ => 0

/-- The slot derivative `X = D Z_{i,i}` of the band scale, read on the chosen
representative of the band logarithm at a lift containing the point. -/
def scaleSlotJet (C : PacketCore Tag F n b) (sign : Bool) (i : Fin m) (lift : Tag)
    (x : ComplexSpace (n + k)) (slot : ComplexDerivativeSlot (n + k)) :
    ComplexSpace (n + k) → ℂ :=
  fun y => complexIndependentJet [slot]
    (fun y' => Complex.exp (repValue (C.logarithm sign i i) lift x y')) y

namespace TailSeries

variable {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}

/-- Two series agree below the cutoff `c`: the same support there, and every
representative of a coefficient of one has a representative of the corresponding
coefficient of the other at the same lift and point with the same germ. -/
def CoefAgree (s s' : TailSeries C D i hi) (c : ℝ) : Prop :=
  (∀ a, a < c → (a ∈ s'.support ↔ a ∈ s.support)) ∧
  ∀ a ∈ s.support, a < c → ∀ sign (t : Tag) (x : ComplexSpace (n + k)),
    (∀ r : RepresentativeAt ((s.coef a).fn sign) t x,
      ∃ r' : RepresentativeAt ((s'.coef a).fn sign) t x,
        ((s'.coef a).fn sign).value r'.representative =ᶠ[nhds x]
          ((s.coef a).fn sign).value r.representative) ∧
    (∀ r' : RepresentativeAt ((s'.coef a).fn sign) t x,
      ∃ r : RepresentativeAt ((s.coef a).fn sign) t x,
        ((s'.coef a).fn sign).value r'.representative =ᶠ[nhds x]
          ((s.coef a).fn sign).value r.representative)

end TailSeries

theorem le_foldr_max_zero (l : List ℝ) : ∀ x ∈ l, x ≤ l.foldr max 0 := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons y l ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact (ih x hx).trans (le_max_right _ _)

theorem foldr_min_one_pos (l : List ℝ) (h : ∀ x ∈ l, 0 < x) : 0 < l.foldr min 1 := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [List.foldr_cons]
    exact lt_min (h y (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem foldr_min_one_le (l : List ℝ) : ∀ x ∈ l, l.foldr min 1 ≤ x := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons y l ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih x hx)

/-- The owning symbol of band `i` at the input point of a fringe point, on the
chosen representative at the lift of band `i`. -/
def symbolGerm (C : PacketCore Tag F n b) (i : Fin m) (slot : ComplexDerivativeSlot (n + k))
    {W : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a)) : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ :=
  fun a sign z => repValue (owningDerivativeFunction C sign i slot) ((E a).lift sign i)
    ((A.test a).input z)

/-- A threshold built from the family's own comparison expressions. -/
def FamilyThreshold {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (H : RateThreshold m) : Prop :=
  ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1

/-- The band weight `W_i^a = exp(-a exp(log Z_{i,i}))` on a representative of the
band logarithm. -/
def bandWeight {C : PacketCore Tag F n b} {sign : Bool} {i : Fin m} {lift : Tag}
    {x : ComplexSpace (n + k)} (ρ : RepresentativeAt (C.logarithm sign i i) lift x) (a : ℝ) :
    ComplexSpace (n + k) → ℂ :=
  fun y => Complex.exp (-(a : ℂ) * Complex.exp ((C.logarithm sign i i).value ρ.representative y))

section

variable {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}
  {W : PacketRequest m n k b} {ι : Type}

/-- The selected fringe of a prepared request. The representatives at
a point are read from this very evaluation and the backward interval
belongs to the prepared request. No further lateness is needed for
representatives. The estimates keep their own family thresholds.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,141–158. -/
def bandFringe (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (a : ι) (sign : Bool) (i : Fin m) : Set ℂ :=
  {z ∈ ((A.test a).geometry.room sign i).fringe |
    (A.test a).workingAnchor - W.backstep ≤ z.re ∧
    (A.test a).CoverAt (E a).domain (E a).backgroundRawDomain z}

/-- On the selected fringe, representatives of all factors are available
at the same input point. This also applies to the factors in a differentiated
series. Source: 04-calculus.tex:95–109,245–313,356–402. -/
theorem mem_bandFringe {A : ControlledPacketTests F b W ι}
    {E : ∀ a, PacketEvaluation C (A.test a)} (B : DifferentiatedPacketBounds A E)
    {a : ι} {sign : Bool} {i : Fin m} {z : ℂ}
    (hz : z ∈ ((A.test a).geometry.room sign i).fringe)
    (time : (A.test a).InWindow B.threshold z.re) :
    z ∈ bandFringe A E a sign i :=
  ⟨hz, time.1, B.coverage a z time⟩

/-- Approximation of the actual functions `g a sign z` (germs at the input point of
the fringe point `z` of member `a`) by the band series `s`, with jets of order at
most `N`, exponent loss `η`, and every cutoff `c ≤ cmax`. The coefficients are read
on representatives at the lift of band `i + 1`, the band weights on representatives
of the band logarithm at the lift of band `i`; any representatives may be used.
Source: 03-separation.tex:132–147; 04-calculus.tex:101–109,141–158,245–313. -/
structure BandApprox (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ) (s : TailSeries C D i hi) (N : ℕ)
    (η cmax : ℝ) : Prop where
  /-- Differentiated terms choose representatives of the coefficients at
  the covered point. Source: 04-calculus.tex:95–109,356–402. -/
  smooth : ∀ a sign z, z ∈ bandFringe A E a sign i →
    ∃ U : Set (ComplexSpace (n + k)), IsOpen U ∧ (A.test a).input z ∈ U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (g a sign z) U
  reps : ∀ c ∈ s.support, c < cmax → ∀ a sign z,
    z ∈ bandFringe A E a sign i →
      Nonempty (RepresentativeAt ((s.coef c).fn sign) ((E a).lift sign ⟨i.val + 1, hi⟩)
        ((A.test a).input z))
  coef_growth : ∀ c ∈ s.support, c < cmax → ∃ (G : ℝ) (H : RateThreshold m),
    FamilyThreshold A H ∧ ∀ a sign z, z ∈ bandFringe A E a sign i →
      H.Ready (A.test a).path z.re →
      ∀ r : RepresentativeAt ((s.coef c).fn sign) ((E a).lift sign ⟨i.val + 1, hi⟩)
        ((A.test a).input z),
        JetBound (((s.coef c).fn sign).value r.representative) ((A.test a).input z) N
          (G * Real.exp (η * (((A.test a).geometry.determination sign i).scale i z).re))
  approx : ∀ c ≤ cmax, ∃ (K : ℝ) (H : RateThreshold m),
    FamilyThreshold A H ∧ ∀ a sign z, z ∈ bandFringe A E a sign i →
      H.Ready (A.test a).path z.re →
      ∀ (ρ : RepresentativeAt (C.logarithm sign i i) ((E a).lift sign i) ((A.test a).input z))
        (r : ∀ c' ∈ s.terms c, RepresentativeAt ((s.coef c').fn sign)
          ((E a).lift sign ⟨i.val + 1, hi⟩) ((A.test a).input z)),
        JetBound (fun y => g a sign z y - ∑ c' ∈ (s.terms c).attach,
            bandWeight ρ c'.1 y * ((s.coef c'.1).fn sign).value (r c'.1 c'.2).representative y)
          ((A.test a).input z) N
          (K * Real.exp (-(c - η) * (((A.test a).geometry.determination sign i).scale i z).re))

/-- Jets of order at most `N` of the functions `g a sign z` at the input points of
the fringe points of band `i` are at most `K exp(κ Re Z_{i,i})` beyond a family
threshold. -/
def FringeBound (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a)) (i : Fin m)
    (g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ) (N : ℕ) (κ : ℝ) : Prop :=
  ∃ (K : ℝ) (H : RateThreshold m), FamilyThreshold A H ∧
    ∀ a sign z, z ∈ bandFringe A E a sign i → H.Ready (A.test a).path z.re →
      JetBound (g a sign z) ((A.test a).input z) N
        (K * Real.exp (κ * (((A.test a).geometry.determination sign i).scale i z).re))


/-- The functions `g a sign z` are smooth near the input points of the fringe points of
band `i`. -/
def FringeSmooth (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a)) (i : Fin m)
    (g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ) : Prop :=
  ∀ a sign z, z ∈ bandFringe A E a sign i →
    ∃ U : Set (ComplexSpace (n + k)), IsOpen U ∧ (A.test a).input z ∈ U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (g a sign z) U

end

end Hilbert16.OwningSymbols
