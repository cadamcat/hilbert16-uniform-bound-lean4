import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.DefinableCoordinates
import Hilbert16.Preparation.DefinableFunctions
import Hilbert16.Preparation.DefinablePolynomialFamilies
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Pending.RootBoxField
import Hilbert16.RegularSubdivision.Pending.RootBoxGood
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableComplexProducts
import Hilbert16.ScalarSubdivision.DefinableLimits
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.TerminalModels.BoxDataChoice
/-! # The definable set of parameter-only data of a simple-root box

For candidate parameter-only data `(p, o, b, y₀)` of a simple-root terminal
box, `RootBoxData` collects: one positive amplitude for which the fibre over
`p` satisfies the profile smallness, the factor ball and the scalar identity;
for each point of the fibre a simple root with a state room for its profile;
and a zero-profile state `y₀` which is a simple root with a state room, or the
far state when no point of the fibre has zero profile. These tuples form a
definable set. Source: 09-subdivision.tex:50–67,370–401.
-/

noncomputable section

namespace Hilbert16.RegularSubdivision

open Set Filter Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

/-- Preimages of definable sets under maps with definable coordinates. -/
theorem globallySubanalytic_map_preimage {N M : ℕ} {B : Set (Space N)}
    (hB : GloballySubanalytic B) (g : Space N → Space M)
    (hg : ∀ j, GloballySubanalyticOn B (fun u => g u j)) {S : Set (Space M)}
    (hS : GloballySubanalytic S) : GloballySubanalytic {u | u ∈ B ∧ g u ∈ S} := by
  have hT : GloballySubanalytic {w : Space (N + M) | (fun j => w (Fin.natAdd N j)) ∈ S} :=
    hS.coordinatePreimage (fun j => Fin.natAdd N j)
  have h := globallySubanalytic_tuple_preimage hB (fun j u => g u j) hg hT
  refine globallySubanalytic_of_iff h (fun u => ?_)
  simp only [mem_ofPred_eq, Fin.append_right]

/-- Equality of two coordinate blocks is definable. -/
theorem globallySubanalytic_coord_eq {N m : ℕ} (f g : Fin m → Fin N) :
    GloballySubanalytic {s : Space N | (fun i => s (f i)) = (fun i => s (g i))} := by
  have hU := globallySubanalytic_univ N
  have h := globallySubanalytic_forall_fin
    (fun i => {s : Space N | s ∈ univ ∧ s (f i) - s (g i) = 0}) fun i =>
      (globallySubanalyticOn_sub (GloballySubanalyticOn.coordinate hU (f i))
        (GloballySubanalyticOn.coordinate hU (g i))).eq_const 0
  refine globallySubanalytic_of_iff h (fun s => ?_)
  simp only [mem_ofPred_eq, mem_univ, true_and, sub_eq_zero, funext_iff]

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The parameter block of a tuple `(p, o, b, y₀)`. -/
def vP (k n : ℕ) (v : Space (a + (k + n + 1))) : Space a :=
  fun i => v (Fin.castAdd (k + n + 1) i)

/-- The ordinary block of a tuple `(p, o, b, y₀)`. -/
def vO (k n : ℕ) (v : Space (a + (k + n + 1))) : Space k :=
  fun i => v (Fin.natAdd a (Fin.castAdd 1 (Fin.castAdd n i)))

/-- The coefficient block of a tuple `(p, o, b, y₀)`. -/
def vB (k n : ℕ) (v : Space (a + (k + n + 1))) : Space n :=
  fun j => v (Fin.natAdd a (Fin.castAdd 1 (Fin.natAdd k j)))

/-- The zero-profile state of a tuple `(p, o, b, y₀)`. -/
def vY0 (k n : ℕ) (v : Space (a + (k + n + 1))) : ℝ :=
  v (Fin.natAdd a (Fin.natAdd (k + n) 0))

@[simp] theorem vP_append {k n : ℕ} (p : Space a) (w : Space (k + n + 1)) :
    vP k n (Fin.append p w) = p :=
  funext fun i => Fin.append_left p w i

@[simp] theorem vO_append {k n : ℕ} (p : Space a) (w : Space (k + n + 1)) :
    vO k n (Fin.append p w) = fun i => w (Fin.castAdd 1 (Fin.castAdd n i)) :=
  funext fun _ => Fin.append_right p w _

@[simp] theorem vB_append {k n : ℕ} (p : Space a) (w : Space (k + n + 1)) :
    vB k n (Fin.append p w) = fun j => w (Fin.castAdd 1 (Fin.natAdd k j)) :=
  funext fun _ => Fin.append_right p w _

@[simp] theorem vY0_append {k n : ℕ} (p : Space a) (w : Space (k + n + 1)) :
    vY0 k n (Fin.append p w) = w (Fin.natAdd (k + n) 0) :=
  Fin.append_right p w _

/-- The data `(o, b, y₀)` as one tuple. -/
def rootData {k n : ℕ} (o : Space k) (b : Space n) (y₀ : ℝ) : Space (k + n + 1) :=
  Fin.append (Fin.append o b) (fun _ : Fin 1 => y₀)

theorem rootData_o {k n : ℕ} (o : Space k) (b : Space n) (y₀ : ℝ) :
    (fun i => rootData o b y₀ (Fin.castAdd 1 (Fin.castAdd n i))) = o := by
  funext i
  simp only [rootData, Fin.append_left]

theorem rootData_b {k n : ℕ} (o : Space k) (b : Space n) (y₀ : ℝ) :
    (fun j => rootData o b y₀ (Fin.castAdd 1 (Fin.natAdd k j))) = b := by
  funext j
  simp only [rootData, Fin.append_left, Fin.append_right]

@[simp] theorem rootData_y {k n : ℕ} (o : Space k) (b : Space n) (y₀ : ℝ) :
    rootData o b y₀ (Fin.natAdd (k + n) 0) = y₀ := by
  simp only [rootData, Fin.append_right]

/-- Candidate parameter-only data `(o, b, y₀)` of a simple-root box over `p`. -/
def RootBoxData (P : ScalarIdentityPiece A) {k n : ℕ} (E : BoundedAnalyticField (k + n + 1))
    (C : ComplexSpace (k + n + 1)) (R ε c : ℝ) (r : Fin n → ℚ) (lam : ℚ)
    (p : Space a) (o : Space k) (b : Space n) (y₀ : ℝ) : Prop :=
  (∃ α : ℝ, 0 < α ∧ ∀ x ∈ P.region, (fun i => x (Fin.castAdd 2 i)) = p →
      Hilbert16.TerminalModels.BoxDataAt P E C R r lam ε 0 o b α x) ∧
    (∀ x ∈ P.region, (fun i => x (Fin.castAdd 2 i)) = p →
      ∃ y, RootGood P E C R ε c r p o b (rootProfileAt P r b x) y) ∧
    (RootGood P E C R ε c r p o b 0 y₀ ∨
      (y₀ = farState C R ∧ ∀ x ∈ P.region, (fun i => x (Fin.castAdd 2 i)) = p →
        rootProfileAt P r b x ≠ 0))

/-- The tuples `(p, o, b, y₀)` satisfying `RootBoxData`. -/
def rootBoxSet (P : ScalarIdentityPiece A) (k n : ℕ) (E : BoundedAnalyticField (k + n + 1))
    (C : ComplexSpace (k + n + 1)) (R ε c : ℝ) (r : Fin n → ℚ) (lam : ℚ) :
    Set (Space (a + (k + n + 1))) :=
  {v | RootBoxData P E C R ε c r lam (vP k n v) (vO k n v) (vB k n v) (vY0 k n v)}

theorem coords_univ {N : ℕ} (i : Fin N) : GloballySubanalyticOn univ (fun s : Space N => s i) :=
  GloballySubanalyticOn.coordinate (globallySubanalytic_univ N) i

/-- The amplitude part of `RootBoxData` is definable. -/
theorem rootBoxSet_part1_definable (P : ScalarIdentityPiece A) (k n : ℕ)
    (E : BoundedAnalyticField (k + n + 1)) (C : ComplexSpace (k + n + 1)) {R : ℝ} (hR : 0 < R)
    (hroom : Metric.ball C (2 * R) ⊆ E.domain) (ε : ℝ) (r : Fin n → ℚ) (lam : ℚ) :
    GloballySubanalytic {v : Space (a + (k + n + 1)) | ∃ α : ℝ, 0 < α ∧ ∀ x ∈ P.region,
      (fun i => x (Fin.castAdd 2 i)) = vP k n v →
        Hilbert16.TerminalModels.BoxDataAt P E C R r lam ε 0 (vO k n v) (vB k n v) α x} := by
  have hS := Hilbert16.TerminalModels.boxDataSet_definable P E C hR hroom r lam ε 0
  have hg : ∀ j, GloballySubanalyticOn univ
      (fun v : Space (a + (k + n + 1)) => Fin.append (vP k n v) (Fin.append (vO k n v) (vB k n v)) j) := by
    intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]
      exact coords_univ _
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp only [Fin.append_left, Fin.append_right]
        exact coords_univ _
      · simp only [Fin.append_right]
        exact coords_univ _
  have h := globallySubanalytic_map_preimage (globallySubanalytic_univ _) _ hg hS
  refine globallySubanalytic_of_iff h (fun v => ?_)
  simp only [Hilbert16.TerminalModels.boxDataSet, mem_ofPred_eq, mem_univ, true_and,
    Fin.append_left, Fin.append_right]

/-- The pointwise root part of `RootBoxData` is definable. -/
theorem rootBoxSet_part2_definable (P : ScalarIdentityPiece A) (k n : ℕ)
    (E : BoundedAnalyticField (k + n + 1)) (C : ComplexSpace (k + n + 1)) {R : ℝ} (hR : 0 < R)
    (hroom : Metric.ball C (2 * R) ⊆ E.domain) (ε c : ℝ) (r : Fin n → ℚ) :
    GloballySubanalytic {v : Space (a + (k + n + 1)) | ∀ x ∈ P.region,
      (fun i => x (Fin.castAdd 2 i)) = vP k n v →
        ∃ y, RootGood P E C R ε c r (vP k n v) (vO k n v) (vB k n v)
          (rootProfileAt P r (vB k n v) x) y} := by
  let M := a + (k + n + 1)
  let B : Set (Space (M + (a + 2) + 1)) := {s | tailOf M (headOf 1 s) ∈ P.region}
  have hB : GloballySubanalytic B :=
    P.region_definable.coordinatePreimage (fun i => Fin.castAdd 1 (Fin.natAdd M i))
  have hcoord (i : Fin (M + (a + 2) + 1)) : GloballySubanalyticOn B (fun s => s i) :=
    GloballySubanalyticOn.coordinate hB i
  have hτ : GloballySubanalyticOn B (fun s => (P.coordinate (tailOf M (headOf 1 s))).1) := by
    have h := P.coordinate_definable 0
    simp only [↓reduceIte] at h
    exact h.coordinatePreimage _
  have hτpos : ∀ s ∈ B, 0 ≤ (P.coordinate (tailOf M (headOf 1 s))).1 :=
    fun s hs => (P.positive_clock _ hs).le
  have hW := globallySubanalytic_map_preimage hB
    (fun s => goodTuple (vP k n (headOf (a + 2) (headOf 1 s))) (vO k n (headOf (a + 2) (headOf 1 s)))
      (vB k n (headOf (a + 2) (headOf 1 s)))
      (rootProfileAt P r (vB k n (headOf (a + 2) (headOf 1 s))) (tailOf M (headOf 1 s)))
      (tailOf (M + (a + 2)) s 0))
    (goodTuple_definable _ _ _ _ _ (fun _ => hcoord _) (fun _ => hcoord _) (fun _ => hcoord _)
      (fun j => globallySubanalyticOn_mul (hcoord _) (globallySubanalyticOn_rpow_rat hτ hτpos (r j)))
      (hcoord _))
    (rootGoodSet_definable P k n E C hR hroom ε c r)
  have hEx := globallySubanalytic_exists_tuple hW
  have hBq : GloballySubanalytic {q : Space (M + (a + 2)) | tailOf M q ∈ P.region} :=
    P.region_definable.coordinatePreimage (fun i => Fin.natAdd M i)
  have hPeq := globallySubanalytic_coord_eq (N := M + (a + 2))
    (fun i : Fin a => Fin.natAdd M (Fin.castAdd 2 i))
    (fun i : Fin a => Fin.castAdd (a + 2) (Fin.castAdd (k + n + 1) i))
  have hQ := globallySubanalytic_forall_tuple
    (globallySubanalytic_imp hBq (globallySubanalytic_imp hPeq hEx))
  refine globallySubanalytic_of_iff hQ (fun v => ?_)
  simp only [B, mem_ofPred_eq, tailOf_append, headOf_append, mem_rootGoodSet, Fin.append_left,
    Fin.append_right]
  constructor
  · intro h x hx hp
    obtain ⟨t, -, ht⟩ := h x hx hp
    exact ⟨t 0, ht⟩
  · intro h x hx hp
    obtain ⟨y, hy⟩ := h x hx hp
    exact ⟨fun _ => y, hx, hy⟩

/-- The zero-profile part of `RootBoxData` is definable. -/
theorem rootBoxSet_part3_definable (P : ScalarIdentityPiece A) (k n : ℕ)
    (E : BoundedAnalyticField (k + n + 1)) (C : ComplexSpace (k + n + 1)) {R : ℝ} (hR : 0 < R)
    (hroom : Metric.ball C (2 * R) ⊆ E.domain) (ε c : ℝ) (r : Fin n → ℚ) :
    GloballySubanalytic {v : Space (a + (k + n + 1)) |
      RootGood P E C R ε c r (vP k n v) (vO k n v) (vB k n v) 0 (vY0 k n v) ∨
        (vY0 k n v = farState C R ∧ ∀ x ∈ P.region, (fun i => x (Fin.castAdd 2 i)) = vP k n v →
          rootProfileAt P r (vB k n v) x ≠ 0)} := by
  let M := a + (k + n + 1)
  have hU := globallySubanalytic_univ M
  have hL := globallySubanalytic_map_preimage hU
    (fun v => goodTuple (vP k n v) (vO k n v) (vB k n v) (0 : Space n) (vY0 k n v))
    (goodTuple_definable _ _ _ _ _ (fun _ => coords_univ _) (fun _ => coords_univ _)
      (fun _ => coords_univ _) (fun _ => GloballySubanalyticOn.const hU 0) (coords_univ _))
    (rootGoodSet_definable P k n E C hR hroom ε c r)
  have hF := (coords_univ (N := M) (Fin.natAdd a (Fin.natAdd (k + n) 0))).eq_const (farState C R)
  let Bq : Set (Space (M + (a + 2))) := {q | tailOf M q ∈ P.region}
  have hBq : GloballySubanalytic Bq :=
    P.region_definable.coordinatePreimage (fun i => Fin.natAdd M i)
  have hτ : GloballySubanalyticOn Bq (fun q => (P.coordinate (tailOf M q)).1) := by
    have h := P.coordinate_definable 0
    simp only [↓reduceIte] at h
    exact h.coordinatePreimage _
  have hτpos : ∀ q ∈ Bq, 0 ≤ (P.coordinate (tailOf M q)).1 :=
    fun q hq => (P.positive_clock _ hq).le
  have hZ := globallySubanalytic_forall_fin
    (fun j => {q : Space (M + (a + 2)) | q ∈ Bq ∧
      vB k n (headOf (a + 2) q) j * Real.rpow (P.coordinate (tailOf M q)).1 (r j : ℝ) = 0})
    fun j => (globallySubanalyticOn_mul (GloballySubanalyticOn.coordinate hBq _)
      (globallySubanalyticOn_rpow_rat hτ hτpos (r j))).eq_const 0
  have hPeq := globallySubanalytic_coord_eq (N := M + (a + 2))
    (fun i : Fin a => Fin.natAdd M (Fin.castAdd 2 i))
    (fun i : Fin a => Fin.castAdd (a + 2) (Fin.castAdd (k + n + 1) i))
  have hQ := globallySubanalytic_forall_tuple
    (globallySubanalytic_imp hBq (globallySubanalytic_imp hPeq hZ.compl))
  refine globallySubanalytic_of_iff (globallySubanalytic_union hL (hF.inter hQ)) (fun v => ?_)
  simp only [Bq, mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff, mem_univ, true_and,
    tailOf_append, headOf_append, mem_rootGoodSet, Fin.append_left, Fin.append_right]
  refine or_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun x => ?_))
  constructor
  · intro h hx hp h0
    refine h hx hp fun j => ⟨hx, ?_⟩
    exact congrFun h0 j
  · intro h hx hp h0
    exact h hx hp (funext fun j => (h0 j).2)

/-- The tuples satisfying `RootBoxData` form a definable set. -/
theorem rootBoxSet_definable (P : ScalarIdentityPiece A) (k n : ℕ)
    (E : BoundedAnalyticField (k + n + 1)) (C : ComplexSpace (k + n + 1)) {R : ℝ} (hR : 0 < R)
    (hroom : Metric.ball C (2 * R) ⊆ E.domain) (ε c : ℝ) (r : Fin n → ℚ) (lam : ℚ) :
    GloballySubanalytic (rootBoxSet P k n E C R ε c r lam) := by
  refine globallySubanalytic_of_iff
    (((rootBoxSet_part1_definable P k n E C hR hroom ε r lam).inter
      (rootBoxSet_part2_definable P k n E C hR hroom ε c r)).inter
      (rootBoxSet_part3_definable P k n E C hR hroom ε c r)) (fun v => ?_)
  simp only [rootBoxSet, RootBoxData, mem_inter_iff, mem_ofPred_eq, and_assoc]

end Hilbert16.RegularSubdivision
