import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.DefinableComposition
import Hilbert16.Preparation.DefinableCoordinates
import Hilbert16.Preparation.DefinableFunctions
import Hilbert16.Preparation.DefinablePolynomialFamilies
import Hilbert16.Preparation.DistinctCenterRecenterCovers
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Pending.RootBoxField
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableComplexProducts
import Hilbert16.ScalarSubdivision.DefinableLimits
import Hilbert16.ScalarSubdivision.DefinablePowers
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.TerminalModels.BoxDataChoice
import Hilbert16.TerminalModels.ContactChartPieces
/-! # The definable set of simple roots with a state room

For candidate parameter-only data `(p, o, b)` of a terminal box, a profile
`Y` and a state `y`, `RootGood` says that `y` is a simple zero of the factor
in the factor ball, and that for every physical point over `p` whose profile
is `Y`, the state is within the tolerance of `y` and the real state window
between them stays in the factor ball with half the derivative margin. These
tuples form a definable set.
-/

noncomputable section

namespace Hilbert16.RegularSubdivision

open Set Filter Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

/-- The initial block of a tuple. -/
def headOf {n : ℕ} (m : ℕ) (s : Space (n + m)) : Space n := fun i => s (Fin.castAdd m i)

/-- The final block of a tuple. -/
def tailOf (n : ℕ) {m : ℕ} (s : Space (n + m)) : Space m := fun i => s (Fin.natAdd n i)

@[simp] theorem headOf_append {n m : ℕ} (u : Space n) (t : Space m) :
    headOf m (Fin.append u t) = u :=
  funext fun i => Fin.append_left u t i

@[simp] theorem tailOf_append {n m : ℕ} (u : Space n) (t : Space m) :
    tailOf n (Fin.append u t) = t :=
  funext fun i => Fin.append_right u t i

theorem globallySubanalytic_forall_tuple {n m : ℕ} {S : Set (Space (n + m))}
    (hS : GloballySubanalytic S) :
    GloballySubanalytic {u : Space n | ∀ t : Space m, Fin.append u t ∈ S} := by
  convert (globallySubanalytic_exists_tuple hS.compl).compl using 1
  ext u
  simp

theorem forall_space_one_iff (Φ : ℝ → Prop) : (∀ t : Space 1, Φ (t 0)) ↔ ∀ w, Φ w :=
  ⟨fun h w => h (fun _ => w), fun h t => h (t 0)⟩

theorem globallySubanalytic_of_iff {n : ℕ} {S T : Set (Space n)} (hS : GloballySubanalytic S)
    (h : ∀ x, x ∈ S ↔ x ∈ T) : GloballySubanalytic T :=
  Set.ext h ▸ hS

theorem coords_headOf {N n m : ℕ} {B : Set (Space N)} {F : Space N → Space (n + m)}
    (hF : ∀ i, GloballySubanalyticOn B (fun s => F s i)) :
    ∀ i, GloballySubanalyticOn B (fun s => headOf m (F s) i) :=
  fun i => hF (Fin.castAdd m i)

theorem coords_tailOf {N n m : ℕ} {B : Set (Space N)} {F : Space N → Space (n + m)}
    (hF : ∀ i, GloballySubanalyticOn B (fun s => F s i)) :
    ∀ i, GloballySubanalyticOn B (fun s => tailOf n (F s) i) :=
  fun i => hF (Fin.natAdd n i)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Pure-time profile values `b_j τ^{r_j}` at a physical point. -/
def rootProfileAt (P : ScalarIdentityPiece A) {n : ℕ} (r : Fin n → ℚ) (b : Space n)
    (x : Space (a + 2)) : Space n :=
  fun j => b j * Real.rpow (P.coordinate x).1 (r j : ℝ)

/-- The state `y` is a simple zero of the factor with data `(o, Y)` in the
factor ball, and for every physical point over `p` with profile `Y` the state
lies within `ε` of `y` and the window between them keeps the factor ball and
half the derivative margin. -/
def RootGood (P : ScalarIdentityPiece A) {k n : ℕ} (E : BoundedAnalyticField (k + n + 1))
    (C : ComplexSpace (k + n + 1)) (R ε c : ℝ) (r : Fin n → ℚ)
    (p : Space a) (o : Space k) (b Y : Space n) (y : ℝ) : Prop :=
  complexify (rootArgs o Y y) ∈ Metric.ball C R ∧ E.realValue (rootArgs o Y y) = 0 ∧
    c ≤ |stateSlope E o Y y| ∧
    ∀ x ∈ P.region, (fun i => x (Fin.castAdd 2 i)) = p → rootProfileAt P r b x = Y →
      |(P.coordinate x).2 - y| < ε ∧ ∀ w ∈ uIcc y (P.coordinate x).2,
        complexify (rootArgs o Y w) ∈ Metric.ball C R ∧ c / 2 ≤ |stateSlope E o Y w|

/-- The tuple `(p, o, b, Y, y)`. -/
def goodTuple {k n : ℕ} (p : Space a) (o : Space k) (b Y : Space n) (y : ℝ) :
    Space (a + k + n + n + 1) :=
  Fin.append (Fin.append (Fin.append (Fin.append p o) b) Y) (fun _ : Fin 1 => y)

/-- The parameter block of a tuple `(p, o, b, Y, y)`. -/
def tupP (k n : ℕ) (u : Space (a + k + n + n + 1)) : Space a :=
  fun i => u (Fin.castAdd 1 (Fin.castAdd n (Fin.castAdd n (Fin.castAdd k i))))

/-- The ordinary block of a tuple `(p, o, b, Y, y)`. -/
def tupO (k n : ℕ) (u : Space (a + k + n + n + 1)) : Space k :=
  fun i => u (Fin.castAdd 1 (Fin.castAdd n (Fin.castAdd n (Fin.natAdd a i))))

/-- The coefficient block of a tuple `(p, o, b, Y, y)`. -/
def tupB (k n : ℕ) (u : Space (a + k + n + n + 1)) : Space n :=
  fun j => u (Fin.castAdd 1 (Fin.castAdd n (Fin.natAdd (a + k) j)))

/-- The profile block of a tuple `(p, o, b, Y, y)`. -/
def tupY (k n : ℕ) (u : Space (a + k + n + n + 1)) : Space n :=
  fun j => u (Fin.castAdd 1 (Fin.natAdd (a + k + n) j))

/-- The state of a tuple `(p, o, b, Y, y)`. -/
def tupS (k n : ℕ) (u : Space (a + k + n + n + 1)) : ℝ :=
  u (Fin.natAdd (a + k + n + n) 0)

@[simp] theorem tupP_goodTuple {k n : ℕ} (p : Space a) (o : Space k) (b Y : Space n) (y : ℝ) :
    tupP k n (goodTuple p o b Y y) = p := by
  funext i
  simp only [tupP, goodTuple, Fin.append_left]

@[simp] theorem tupO_goodTuple {k n : ℕ} (p : Space a) (o : Space k) (b Y : Space n) (y : ℝ) :
    tupO k n (goodTuple p o b Y y) = o := by
  funext i
  simp only [tupO, goodTuple, Fin.append_left, Fin.append_right]

@[simp] theorem tupB_goodTuple {k n : ℕ} (p : Space a) (o : Space k) (b Y : Space n) (y : ℝ) :
    tupB k n (goodTuple p o b Y y) = b := by
  funext i
  simp only [tupB, goodTuple, Fin.append_left, Fin.append_right]

@[simp] theorem tupY_goodTuple {k n : ℕ} (p : Space a) (o : Space k) (b Y : Space n) (y : ℝ) :
    tupY k n (goodTuple p o b Y y) = Y := by
  funext i
  simp only [tupY, goodTuple, Fin.append_left, Fin.append_right]

@[simp] theorem tupS_goodTuple {k n : ℕ} (p : Space a) (o : Space k) (b Y : Space n) (y : ℝ) :
    tupS k n (goodTuple p o b Y y) = y := by
  simp only [tupS, goodTuple, Fin.append_right]

section Transport

variable {N k n : ℕ} {B : Set (Space N)} {F : Space N → Space (a + k + n + n + 1)}

theorem coords_tupP (hF : ∀ i, GloballySubanalyticOn B (fun s => F s i)) :
    ∀ i, GloballySubanalyticOn B (fun s => tupP k n (F s) i) :=
  fun i => hF (Fin.castAdd 1 (Fin.castAdd n (Fin.castAdd n (Fin.castAdd k i))))

theorem coords_tupO (hF : ∀ i, GloballySubanalyticOn B (fun s => F s i)) :
    ∀ i, GloballySubanalyticOn B (fun s => tupO k n (F s) i) :=
  fun i => hF (Fin.castAdd 1 (Fin.castAdd n (Fin.castAdd n (Fin.natAdd a i))))

theorem coords_tupB (hF : ∀ i, GloballySubanalyticOn B (fun s => F s i)) :
    ∀ i, GloballySubanalyticOn B (fun s => tupB k n (F s) i) :=
  fun i => hF (Fin.castAdd 1 (Fin.castAdd n (Fin.natAdd (a + k) i)))

theorem coords_tupY (hF : ∀ i, GloballySubanalyticOn B (fun s => F s i)) :
    ∀ i, GloballySubanalyticOn B (fun s => tupY k n (F s) i) :=
  fun i => hF (Fin.castAdd 1 (Fin.natAdd (a + k + n) i))

theorem coord_tupS (hF : ∀ i, GloballySubanalyticOn B (fun s => F s i)) :
    GloballySubanalyticOn B (fun s => tupS k n (F s)) :=
  hF (Fin.natAdd (a + k + n + n) 0)

end Transport

/-- The coordinates of `goodTuple` of definable blocks are definable. -/
theorem goodTuple_definable {k n N : ℕ} {B : Set (Space N)} (p : Space N → Space a)
    (o : Space N → Space k) (b Y : Space N → Space n) (y : Space N → ℝ)
    (hp : ∀ i, GloballySubanalyticOn B (fun s => p s i))
    (ho : ∀ i, GloballySubanalyticOn B (fun s => o s i))
    (hb : ∀ i, GloballySubanalyticOn B (fun s => b s i))
    (hY : ∀ i, GloballySubanalyticOn B (fun s => Y s i))
    (hy : GloballySubanalyticOn B y) :
    ∀ j, GloballySubanalyticOn B (fun s => goodTuple (p s) (o s) (b s) (Y s) (y s) j) := by
  intro j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · simpa only [goodTuple, Fin.append_left] using hp j
        · simpa only [goodTuple, Fin.append_left, Fin.append_right] using ho j
      · simpa only [goodTuple, Fin.append_left, Fin.append_right] using hb j
    · simpa only [goodTuple, Fin.append_left, Fin.append_right] using hY j
  · simpa only [goodTuple, Fin.append_right] using hy

/-- The coordinates of `rootArgs` of definable blocks are definable. -/
theorem rootArgs_definable {k n N : ℕ} {B : Set (Space N)}
    (o : Space N → Space k) (Y : Space N → Space n) (y : Space N → ℝ)
    (ho : ∀ i, GloballySubanalyticOn B (fun s => o s i))
    (hY : ∀ i, GloballySubanalyticOn B (fun s => Y s i))
    (hy : GloballySubanalyticOn B y) :
    ∀ j, GloballySubanalyticOn B (fun s => rootArgs (o s) (Y s) (y s) j) := by
  intro j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa only [rootArgs, Fin.append_left] using ho j
    · simpa only [rootArgs, Fin.append_left, Fin.append_right] using hY j
  · simpa only [rootArgs, Fin.append_right] using hy

/-- The factor-ball condition of definable arguments is definable. -/
theorem rootArgs_ball_definable {k n N : ℕ} {B : Set (Space N)} (hB : GloballySubanalytic B)
    (o : Space N → Space k) (Y : Space N → Space n) (y : Space N → ℝ)
    (ho : ∀ i, GloballySubanalyticOn B (fun s => o s i))
    (hY : ∀ i, GloballySubanalyticOn B (fun s => Y s i))
    (hy : GloballySubanalyticOn B y) (C : ComplexSpace (k + n + 1)) {R : ℝ} (hR : 0 < R) :
    GloballySubanalytic {s | s ∈ B ∧ complexify (rootArgs (o s) (Y s) (y s)) ∈ Metric.ball C R} := by
  have h := Hilbert16.TerminalModels.globallySubanalytic_complex_ball hB
    (fun j s => rootArgs (o s) (Y s) (y s) j) (rootArgs_definable o Y y ho hY hy) C hR
  exact h

/-- The value and state slope of the field at definable arguments in the ball
are definable there. -/
theorem rootArgs_value_slope_definable {k n N : ℕ} {B : Set (Space N)}
    (hB : GloballySubanalytic B)
    (o : Space N → Space k) (Y : Space N → Space n) (y : Space N → ℝ)
    (ho : ∀ i, GloballySubanalyticOn B (fun s => o s i))
    (hY : ∀ i, GloballySubanalyticOn B (fun s => Y s i))
    (hy : GloballySubanalyticOn B y) (E : BoundedAnalyticField (k + n + 1))
    (C : ComplexSpace (k + n + 1)) {R : ℝ} (hR : 0 < R)
    (hroom : Metric.ball C (2 * R) ⊆ E.domain) :
    GloballySubanalyticOn {s | s ∈ B ∧ complexify (rootArgs (o s) (Y s) (y s)) ∈ Metric.ball C R}
        (fun s => E.realValue (rootArgs (o s) (Y s) (y s))) ∧
      GloballySubanalyticOn
        {s | s ∈ B ∧ complexify (rootArgs (o s) (Y s) (y s)) ∈ Metric.ball C R}
        (fun s => stateSlope E (o s) (Y s) (y s)) := by
  have hD := rootArgs_ball_definable hB o Y y ho hY hy C hR
  have hsub : {s | s ∈ B ∧ complexify (rootArgs (o s) (Y s) (y s)) ∈ Metric.ball C R} ⊆ B :=
    fun s hs => hs.1
  have hargs := fun j => globallySubanalyticOn_mono (rootArgs_definable o Y y ho hY hy j) hD hsub
  have hmaps : MapsTo (fun s => rootArgs (o s) (Y s) (y s))
      {s | s ∈ B ∧ complexify (rootArgs (o s) (Y s) (y s)) ∈ Metric.ball C R}
      {y : Space (k + n + 1) | complexify y ∈ Metric.ball C R} := fun s hs => hs.2
  refine ⟨(Hilbert16.TerminalModels.realValue_definable_on_ball E C hR hroom).comp hD _
    hargs hmaps, ?_⟩
  exact (directional_definable_on_ball E C hR hroom
    (rootArgs (0 : Space k) (0 : Space n) 1)).comp hD _ hargs hmaps

/-- The window condition, at the level of a tuple `(p, o, b, Y, y)`, a
physical point `x` and a window state `w`, is definable. -/
theorem rootGood_window_definable (P : ScalarIdentityPiece A) (k n : ℕ)
    (E : BoundedAnalyticField (k + n + 1)) (C : ComplexSpace (k + n + 1)) {R : ℝ} (hR : 0 < R)
    (hroom : Metric.ball C (2 * R) ⊆ E.domain) (c : ℝ) :
    GloballySubanalytic {s : Space (a + k + n + n + 1 + (a + 2) + 1) |
      tailOf (a + k + n + n + 1) (headOf 1 s) ∈ P.region →
      tailOf (a + k + n + n + 1 + (a + 2)) s 0 ∈
          uIcc (tupS k n (headOf (a + 2) (headOf 1 s)))
            (P.coordinate (tailOf (a + k + n + n + 1) (headOf 1 s))).2 →
        complexify (rootArgs (tupO k n (headOf (a + 2) (headOf 1 s)))
            (tupY k n (headOf (a + 2) (headOf 1 s)))
            (tailOf (a + k + n + n + 1 + (a + 2)) s 0)) ∈ Metric.ball C R ∧
        c / 2 ≤ |stateSlope E (tupO k n (headOf (a + 2) (headOf 1 s)))
            (tupY k n (headOf (a + 2) (headOf 1 s)))
            (tailOf (a + k + n + n + 1 + (a + 2)) s 0)|} := by
  let B : Set (Space (a + k + n + n + 1 + (a + 2) + 1)) :=
    {s | tailOf (a + k + n + n + 1) (headOf 1 s) ∈ P.region}
  have hB : GloballySubanalytic B :=
    P.region_definable.coordinatePreimage (fun i => Fin.castAdd 1 (Fin.natAdd (a + k + n + n + 1) i))
  have hcoord (i : Fin (a + k + n + n + 1 + (a + 2) + 1)) :
      GloballySubanalyticOn B (fun s => s i) := GloballySubanalyticOn.coordinate hB i
  have hz : GloballySubanalyticOn B
      (fun s => (P.coordinate (tailOf (a + k + n + n + 1) (headOf 1 s))).2) := by
    have h := P.coordinate_definable 1
    simp only [one_ne_zero, ↓reduceIte] at h
    exact h.coordinatePreimage (fun i => Fin.castAdd 1 (Fin.natAdd (a + k + n + n + 1) i))
  have hu : ∀ i, GloballySubanalyticOn B (fun s => headOf (a + 2) (headOf 1 s) i) :=
    coords_headOf (F := fun s => headOf 1 s) (coords_headOf (F := fun s => s) hcoord)
  have hy : GloballySubanalyticOn B (fun s => tupS k n (headOf (a + 2) (headOf 1 s))) :=
    coord_tupS (F := fun s => headOf (a + 2) (headOf 1 s)) hu
  have hw : GloballySubanalyticOn B (fun s => tailOf (a + k + n + n + 1 + (a + 2)) s 0) :=
    coords_tailOf (F := fun s => s) hcoord 0
  have hI : GloballySubanalytic
      (({s | s ∈ B ∧ tupS k n (headOf (a + 2) (headOf 1 s)) ≤
          tailOf (a + k + n + n + 1 + (a + 2)) s 0} ∩
        {s | s ∈ B ∧ tailOf (a + k + n + n + 1 + (a + 2)) s 0 ≤
          (P.coordinate (tailOf (a + k + n + n + 1) (headOf 1 s))).2}) ∪
      ({s | s ∈ B ∧ (P.coordinate (tailOf (a + k + n + n + 1) (headOf 1 s))).2 ≤
          tailOf (a + k + n + n + 1 + (a + 2)) s 0} ∩
        {s | s ∈ B ∧ tailOf (a + k + n + n + 1 + (a + 2)) s 0 ≤
          tupS k n (headOf (a + 2) (headOf 1 s))})) :=
    globallySubanalytic_union
      ((GloballySubanalyticOn.le_locus hB hy hw).inter (GloballySubanalyticOn.le_locus hB hw hz))
      ((GloballySubanalyticOn.le_locus hB hz hw).inter (GloballySubanalyticOn.le_locus hB hw hy))
  have hU := globallySubanalytic_univ (a + k + n + n + 1 + (a + 2) + 1)
  have hUc (i : Fin (a + k + n + n + 1 + (a + 2) + 1)) :
      GloballySubanalyticOn univ (fun s => s i) := GloballySubanalyticOn.coordinate hU i
  have hUu : ∀ i, GloballySubanalyticOn univ (fun s => headOf (a + 2) (headOf 1 s) i) :=
    coords_headOf (F := fun s => headOf 1 s) (coords_headOf (F := fun s => s) hUc)
  have hUo := coords_tupO (k := k) (n := n) (F := fun s => headOf (a + 2) (headOf 1 s)) hUu
  have hUY := coords_tupY (k := k) (n := n) (F := fun s => headOf (a + 2) (headOf 1 s)) hUu
  have hUw : GloballySubanalyticOn univ (fun s => tailOf (a + k + n + n + 1 + (a + 2)) s 0) :=
    coords_tailOf (F := fun s => s) hUc 0
  have hBall := rootArgs_ball_definable hU (fun s => tupO k n (headOf (a + 2) (headOf 1 s)))
    (fun s => tupY k n (headOf (a + 2) (headOf 1 s)))
    (fun s => tailOf (a + k + n + n + 1 + (a + 2)) s 0) hUo hUY hUw C hR
  obtain ⟨-, hslope⟩ := rootArgs_value_slope_definable hU
    (fun s => tupO k n (headOf (a + 2) (headOf 1 s)))
    (fun s => tupY k n (headOf (a + 2) (headOf 1 s)))
    (fun s => tailOf (a + k + n + n + 1 + (a + 2)) s 0) hUo hUY hUw E C hR hroom
  have hM := GloballySubanalyticOn.le_locus hBall (GloballySubanalyticOn.const hBall (c / 2))
    (globallySubanalyticOn_abs hslope)
  have hS := globallySubanalytic_imp hB (globallySubanalytic_imp hI hM)
  refine globallySubanalytic_of_iff hS (fun s => ?_)
  simp only [B, mem_ofPred_eq, mem_union, mem_inter_iff, mem_univ, true_and, Set.mem_uIcc]
  constructor
  · intro h hx hI
    refine h hx ?_
    rcases hI with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨⟨hx, h1⟩, hx, h2⟩
    · exact Or.inr ⟨⟨hx, h1⟩, hx, h2⟩
  · intro h hx hI
    refine h hx ?_
    rcases hI with ⟨⟨-, h1⟩, -, h2⟩ | ⟨⟨-, h1⟩, -, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩

/-- The state-room condition over all points `x` of a fiber with profile
`Y`, at the level of a tuple `(p, o, b, Y, y)` and a physical point, is
definable. -/
theorem rootGood_point_definable (P : ScalarIdentityPiece A) (k n : ℕ)
    (E : BoundedAnalyticField (k + n + 1)) (C : ComplexSpace (k + n + 1)) {R : ℝ} (hR : 0 < R)
    (hroom : Metric.ball C (2 * R) ⊆ E.domain) (ε c : ℝ) (r : Fin n → ℚ) :
    GloballySubanalytic {q : Space (a + k + n + n + 1 + (a + 2)) |
      tailOf (a + k + n + n + 1) q ∈ P.region →
      (fun i => tailOf (a + k + n + n + 1) q (Fin.castAdd 2 i)) = tupP k n (headOf (a + 2) q) →
      rootProfileAt P r (tupB k n (headOf (a + 2) q)) (tailOf (a + k + n + n + 1) q) =
        tupY k n (headOf (a + 2) q) →
      |(P.coordinate (tailOf (a + k + n + n + 1) q)).2 - tupS k n (headOf (a + 2) q)| < ε ∧
      ∀ w ∈ uIcc (tupS k n (headOf (a + 2) q)) (P.coordinate (tailOf (a + k + n + n + 1) q)).2,
        complexify (rootArgs (tupO k n (headOf (a + 2) q)) (tupY k n (headOf (a + 2) q)) w) ∈
            Metric.ball C R ∧
          c / 2 ≤ |stateSlope E (tupO k n (headOf (a + 2) q)) (tupY k n (headOf (a + 2) q)) w|} := by
  let B : Set (Space (a + k + n + n + 1 + (a + 2))) :=
    {q | tailOf (a + k + n + n + 1) q ∈ P.region}
  have hB : GloballySubanalytic B :=
    P.region_definable.coordinatePreimage (fun i => Fin.natAdd (a + k + n + n + 1) i)
  have hcoord (i : Fin (a + k + n + n + 1 + (a + 2))) :
      GloballySubanalyticOn B (fun s => s i) := GloballySubanalyticOn.coordinate hB i
  have hτ : GloballySubanalyticOn B (fun q => (P.coordinate (tailOf (a + k + n + n + 1) q)).1) := by
    have h := P.coordinate_definable 0
    simp only [↓reduceIte] at h
    exact h.coordinatePreimage _
  have hz : GloballySubanalyticOn B (fun q => (P.coordinate (tailOf (a + k + n + n + 1) q)).2) := by
    have h := P.coordinate_definable 1
    simp only [one_ne_zero, ↓reduceIte] at h
    exact h.coordinatePreimage _
  have hτpos : ∀ q ∈ B, 0 ≤ (P.coordinate (tailOf (a + k + n + n + 1) q)).1 :=
    fun q hq => (P.positive_clock _ hq).le
  have hU := globallySubanalytic_univ (a + k + n + n + 1 + (a + 2))
  have hPeq : GloballySubanalytic {q : Space (a + k + n + n + 1 + (a + 2)) | ∀ i : Fin a,
      q ∈ {q | q ∈ univ ∧ tailOf (a + k + n + n + 1) q (Fin.castAdd 2 i) -
        tupP k n (headOf (a + 2) q) i = 0}} :=
    globallySubanalytic_forall_fin _ fun i =>
      (globallySubanalyticOn_sub (GloballySubanalyticOn.coordinate hU _)
        (GloballySubanalyticOn.coordinate hU _)).eq_const 0
  have hYeq : GloballySubanalytic {q : Space (a + k + n + n + 1 + (a + 2)) | ∀ j : Fin n,
      q ∈ {q | q ∈ B ∧ tupB k n (headOf (a + 2) q) j *
          Real.rpow (P.coordinate (tailOf (a + k + n + n + 1) q)).1 (r j : ℝ) -
        tupY k n (headOf (a + 2) q) j = 0}} :=
    globallySubanalytic_forall_fin _ fun j =>
      (globallySubanalyticOn_sub (globallySubanalyticOn_mul (hcoord _)
        (globallySubanalyticOn_rpow_rat hτ hτpos (r j))) (hcoord _)).eq_const 0
  have hLt : GloballySubanalytic {q | q ∈ B ∧
      |(P.coordinate (tailOf (a + k + n + n + 1) q)).2 - tupS k n (headOf (a + 2) q)| < ε} :=
    globallySubanalytic_lt (globallySubanalyticOn_abs (globallySubanalyticOn_sub hz (hcoord _)))
      (GloballySubanalyticOn.const hB ε)
  have hF := globallySubanalytic_forall_tuple (rootGood_window_definable P k n E C hR hroom c)
  have hS := globallySubanalytic_imp hB (globallySubanalytic_imp hPeq
    (globallySubanalytic_imp hYeq (hLt.inter hF)))
  convert hS using 1
  ext q
  simp only [B, mem_ofPred_eq, mem_inter_iff, mem_univ, true_and, headOf_append, tailOf_append]
  constructor
  · intro h hx hp hY
    have hp' : (fun i => tailOf (a + k + n + n + 1) q (Fin.castAdd 2 i)) =
        tupP k n (headOf (a + 2) q) := funext fun i => sub_eq_zero.mp (hp i)
    have hY' : rootProfileAt P r (tupB k n (headOf (a + 2) q)) (tailOf (a + k + n + n + 1) q) =
        tupY k n (headOf (a + 2) q) := funext fun j => sub_eq_zero.mp (hY j).2
    obtain ⟨h1, h2⟩ := h hx hp' hY'
    exact ⟨⟨hx, h1⟩, fun t _ ht => h2 (t 0) ht⟩
  · intro h hx hp hY
    obtain ⟨⟨-, h1⟩, h2⟩ := h hx (fun i => sub_eq_zero.mpr (congrFun hp i))
      (fun j => ⟨hx, sub_eq_zero.mpr (congrFun hY j)⟩)
    exact ⟨h1, fun w hw => h2 (fun _ => w) hx hw⟩

/-- The tuples `(p, o, b, Y, y)` satisfying `RootGood`. -/
def rootGoodSet (P : ScalarIdentityPiece A) (k n : ℕ) (E : BoundedAnalyticField (k + n + 1))
    (C : ComplexSpace (k + n + 1)) (R ε c : ℝ) (r : Fin n → ℚ) :
    Set (Space (a + k + n + n + 1)) :=
  {u | RootGood P E C R ε c r (tupP k n u) (tupO k n u) (tupB k n u) (tupY k n u) (tupS k n u)}

theorem mem_rootGoodSet {P : ScalarIdentityPiece A} {k n : ℕ} {E : BoundedAnalyticField (k + n + 1)}
    {C : ComplexSpace (k + n + 1)} {R ε c : ℝ} {r : Fin n → ℚ}
    {p : Space a} {o : Space k} {b Y : Space n} {y : ℝ} :
    goodTuple p o b Y y ∈ rootGoodSet P k n E C R ε c r ↔ RootGood P E C R ε c r p o b Y y := by
  simp only [rootGoodSet, mem_ofPred_eq, tupP_goodTuple, tupO_goodTuple, tupB_goodTuple,
    tupY_goodTuple, tupS_goodTuple]

/-- The tuples satisfying `RootGood` form a definable set. -/
theorem rootGoodSet_definable (P : ScalarIdentityPiece A) (k n : ℕ)
    (E : BoundedAnalyticField (k + n + 1)) (C : ComplexSpace (k + n + 1)) {R : ℝ} (hR : 0 < R)
    (hroom : Metric.ball C (2 * R) ⊆ E.domain) (ε c : ℝ) (r : Fin n → ℚ) :
    GloballySubanalytic (rootGoodSet P k n E C R ε c r) := by
  have hU := globallySubanalytic_univ (a + k + n + n + 1)
  have hUc (i : Fin (a + k + n + n + 1)) :
      GloballySubanalyticOn univ (fun s => s i) := GloballySubanalyticOn.coordinate hU i
  have hBall := rootArgs_ball_definable hU (fun u => tupO k n u) (fun u => tupY k n u)
    (fun u => tupS k n u) (fun i => hUc _) (fun i => hUc _) (hUc _) C hR
  obtain ⟨hval, hslope⟩ := rootArgs_value_slope_definable hU (fun u => tupO k n u)
    (fun u => tupY k n u) (fun u => tupS k n u) (fun i => hUc _) (fun i => hUc _) (hUc _)
    E C hR hroom
  have hZ := hval.eq_const 0
  have hM := GloballySubanalyticOn.le_locus hBall (GloballySubanalyticOn.const hBall c)
    (globallySubanalyticOn_abs hslope)
  have hF := globallySubanalytic_forall_tuple (rootGood_point_definable P k n E C hR hroom ε c r)
  convert (hZ.inter hM).inter hF using 1
  ext u
  simp only [rootGoodSet, RootGood, mem_ofPred_eq, mem_inter_iff, mem_univ, true_and,
    headOf_append, tailOf_append]
  constructor
  · rintro ⟨hb, hz, hm, h⟩
    exact ⟨⟨⟨hb, hz⟩, hb, hm⟩, fun x hx hp hY => h x hx hp hY⟩
  · rintro ⟨⟨⟨hb, hz⟩, -, hm⟩, h⟩
    exact ⟨hb, hz, hm, fun x hx hp hY => h x hx hp hY⟩

end Hilbert16.RegularSubdivision
