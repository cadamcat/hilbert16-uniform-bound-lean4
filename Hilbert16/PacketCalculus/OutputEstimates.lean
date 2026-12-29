import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.AngularControlTransport
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftSubRooms
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthSubRooms
import Hilbert16.PacketCalculus.OutputEstimatesPendingRooms
/-!
# Analytic legs for the polynomial output core

Mathematical content: the three analytic `PacketData` fields (`estimates`,
`independent_tests`, `compatible_extension`) for the finite polynomial output
core `polyPacketCore A p` (see `04-calculus.tex:245–313`), stated against an
arbitrary planned-request parameter supplied by the output-core owner.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
variable {C : PacketCore Tag F n b} {s : ℕ} {A : PacketTuple C s}
  {p : PacketPolynomial s}
variable (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (polyPacketCore A p) R)
variable (D : PacketData C)

/-- Explicit constant for the polynomial growth bound, by recursion. -/
def polyBoundC : PacketPolynomial s → ℝ
  | .constant z => max 1 ‖z‖
  | .input _ => 1
  | .add f g => polyBoundC f + polyBoundC g
  | .mul f g => polyBoundC f * polyBoundC g

/-- Single-step product (Leibniz) rule for independent jets. -/
theorem complexIndependentJet_mul_cons {d : ℕ} (slot : ComplexDerivativeSlot d)
    (rest : List (ComplexDerivativeSlot d)) (f g : ComplexSpace d → ℂ)
    (x : ComplexSpace d)
    (hf : DifferentiableAt ℝ (complexIndependentJet rest f) x)
    (hg : DifferentiableAt ℝ (complexIndependentJet rest g) x)
    (hfg : ∀ y, complexIndependentJet rest (fun z => f z * g z) y
      = complexIndependentJet rest f y * complexIndependentJet rest g y) :
    complexIndependentJet (slot :: rest) (fun z => f z * g z) x
      = complexIndependentJet (slot :: rest) f x * complexIndependentJet rest g x
        + complexIndependentJet rest f x * complexIndependentJet (slot :: rest) g x := by
  have hfun : complexIndependentJet rest (fun z => f z * g z)
      = fun y => complexIndependentJet rest f y * complexIndependentJet rest g y :=
    funext hfg
  show fderiv ℝ (complexIndependentJet rest (fun z => f z * g z)) x
      (Pi.single slot.1 (if slot.2 then Complex.I else 1))
    = fderiv ℝ (complexIndependentJet rest f) x
      (Pi.single slot.1 (if slot.2 then Complex.I else 1))
      * complexIndependentJet rest g x
    + complexIndependentJet rest f x * fderiv ℝ (complexIndependentJet rest g) x
      (Pi.single slot.1 (if slot.2 then Complex.I else 1))
  rw [hfun, fderiv_fun_mul hf hg]
  show (complexIndependentJet rest f x • fderiv ℝ (complexIndependentJet rest g) x
    + complexIndependentJet rest g x • fderiv ℝ (complexIndependentJet rest f) x)
    (Pi.single slot.1 (if slot.2 then Complex.I else 1)) = _
  rw [add_apply]
  show complexIndependentJet rest f x
      • fderiv ℝ (complexIndependentJet rest g) x
        (Pi.single slot.1 (if slot.2 then Complex.I else 1))
    + complexIndependentJet rest g x
      • fderiv ℝ (complexIndependentJet rest f) x
        (Pi.single slot.1 (if slot.2 then Complex.I else 1)) = _
  rw [smul_eq_mul, smul_eq_mul]
  ring

/-- `EventuallyEq` form of the single-step add rule (for domain-localized
induction: only germ agreement near `x` is needed). -/
theorem complexIndependentJet_add_cons_eventually {d : ℕ}
    (slot : ComplexDerivativeSlot d)
    (rest : List (ComplexDerivativeSlot d)) (f g : ComplexSpace d → ℂ)
    (x : ComplexSpace d)
    (hfg : complexIndependentJet rest (fun z => f z + g z) =ᶠ[𝓝 x]
      fun y => complexIndependentJet rest f y + complexIndependentJet rest g y)
    (hf : DifferentiableAt ℝ (complexIndependentJet rest f) x)
    (hg : DifferentiableAt ℝ (complexIndependentJet rest g) x) :
    complexIndependentJet (slot :: rest) (fun z => f z + g z) x
      = complexIndependentJet (slot :: rest) f x
        + complexIndependentJet (slot :: rest) g x := by
  show fderiv ℝ (complexIndependentJet rest (fun z => f z + g z)) x
      (Pi.single slot.1 (if slot.2 then Complex.I else 1))
    = fderiv ℝ (complexIndependentJet rest f) x
      (Pi.single slot.1 (if slot.2 then Complex.I else 1))
    + fderiv ℝ (complexIndependentJet rest g) x
      (Pi.single slot.1 (if slot.2 then Complex.I else 1))
  rw [hfg.fderiv_eq, fderiv_fun_add hf hg, add_apply]

/-- Jets of a sum split at every point of an open domain, for every word. -/
theorem complexIndependentJet_add_all {d : ℕ} (w : List (ComplexDerivativeSlot d))
    (f g : ComplexSpace d → ℂ) (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hf : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u f) y)
    (hg : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u g) y) :
    ∀ x ∈ D, complexIndependentJet w (fun z => f z + g z) x
      = complexIndependentJet w f x + complexIndependentJet w g x := by
  induction w with
  | nil => intro x _; rfl
  | cons slot rest ih =>
    intro x hx
    exact complexIndependentJet_add_cons_eventually slot rest f g x
      (by filter_upwards [hD.mem_nhds hx] with y hy using ih y hy)
      (hf rest x hx) (hg rest x hx)

/-- A finite indexed list-sum of functions is differentiable when each
member is (single-map form, avoiding function-composition matching). -/
theorem differentiableAt_list_sum_indexed {d : ℕ} {α : Type*}
    (L : List α) (G : α → ComplexSpace d → ℂ)
    (x : ComplexSpace d) (h : ∀ a ∈ L, DifferentiableAt ℝ (G a) x) :
    DifferentiableAt ℝ (fun y => (L.map fun a => G a y).sum) x := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha : DifferentiableAt ℝ (G a) x := h a List.mem_cons_self
    have hL : DifferentiableAt ℝ (fun y => (L.map fun b => G b y).sum) x :=
      ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    have hfun : (fun y => (((a :: L).map fun b => G b y).sum))
        = (fun y => G a y + (L.map fun b => G b y).sum) := by
      funext y; simp [List.sum_cons]
    rw [hfun]
    exact ha.add hL

/-- `fderiv` distributes over a single-mapped finite list-sum. -/
theorem fderiv_list_sum_indexed {d : ℕ} {α : Type*} (L : List α)
    (G : α → ComplexSpace d → ℂ) (x : ComplexSpace d) (v : ComplexSpace d)
    (h : ∀ a ∈ L, DifferentiableAt ℝ (fun y => G a y) x) :
    fderiv ℝ (fun y => (L.map fun a => G a y).sum) x v =
      ((L.map fun a => fderiv ℝ (fun y => G a y) x v).sum) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha : DifferentiableAt ℝ (fun y => G a y) x := h a List.mem_cons_self
    have hLmem : ∀ b ∈ L, DifferentiableAt ℝ (fun y => G b y) x :=
      fun b hb => h b (List.mem_cons_of_mem a hb)
    have hL := differentiableAt_list_sum_indexed L G x hLmem
    have hfun : (fun y => (((a :: L).map fun b => G b y).sum))
        = (fun y => G a y + (L.map fun b => G b y).sum) := by
      funext y; simp [List.sum_cons]
    have hsum : ((((a :: L).map fun b => fderiv ℝ (fun y => G b y) x v).sum))
        = fderiv ℝ (fun y => G a y) x v + ((L.map fun b => fderiv ℝ (fun y => G b y) x v).sum) := by
      simp [List.sum_cons]
    rw [hfun, fderiv_fun_add ha hL, hsum]
    exact congrArg₂ (· + ·) rfl (ih hLmem)

/-- Pointwise Leibniz rule for `fderiv` of an explicit product pair. -/
theorem fderiv_mul_pair {d : ℕ} (A B : ComplexSpace d → ℂ)
    (x v : ComplexSpace d)
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
    fderiv ℝ (fun y => A y * B y) x v
      = fderiv ℝ A x v * B x + A x * fderiv ℝ B x v := by
  rw [fderiv_fun_mul hA hB, add_apply]
  show A x • fderiv ℝ B x v + B x • fderiv ℝ A x v = _
  rw [smul_eq_mul, smul_eq_mul]
  ring

/-- Explicit subword-split list for the Leibniz rule: every pair distributes
the word's slots between the two factors. The term list depends only on the
word, giving uniform (family-independent) term counts. -/
def wordSplits {d : ℕ} : List (ComplexDerivativeSlot d)
    → List (List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d))
  | [] => [([], [])]
  | slot :: rest => (wordSplits rest).map (fun p => (slot :: p.1, p.2))
      ++ (wordSplits rest).map (fun p => (p.1, slot :: p.2))

/-- Split pairs preserve total word length. -/
theorem wordSplits_length {d : ℕ} (w : List (ComplexDerivativeSlot d)) :
    ∀ p ∈ wordSplits w, p.1.length + p.2.length = w.length := by
  induction w with
  | nil =>
    intro p hp
    simp only [wordSplits, List.mem_singleton] at hp
    subst hp
    simp
  | cons slot rest ih =>
    intro p hp
    simp only [wordSplits, List.mem_append, List.mem_map] at hp
    obtain (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) := hp
    · have hq := ih q hq
      simp only [List.length_cons] at hq ⊢
      omega
    · have hq := ih q hq
      simp only [List.length_cons] at hq ⊢
      omega

/-- Full Leibniz rule with the canonical `wordSplits` term list: the jet of a
product is a finite sum over subword splits depending only on the word
(controlled-family uniformity: the count is independent of the test family). -/
theorem complexIndependentJet_mul_all_explicit {d : ℕ}
    (w : List (ComplexDerivativeSlot d))
    (f g : ComplexSpace d → ℂ) (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hf : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u f) y)
    (hg : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u g) y) :
    ∀ x ∈ D, complexIndependentJet w (fun z => f z * g z) x
      = ((wordSplits w).map fun p =>
        complexIndependentJet p.1 f x * complexIndependentJet p.2 g x).sum := by
  induction w with
  | nil =>
    intro x _
    simp only [wordSplits, complexIndependentJet, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
  | cons slot rest ih =>
    intro x hx
    simp only [wordSplits]
    have hnear : complexIndependentJet rest (fun z => f z * g z) =ᶠ[𝓝 x]
        fun y => ((wordSplits rest).map fun p =>
          complexIndependentJet p.1 f y * complexIndependentJet p.2 g y).sum := by
      filter_upwards [hD.mem_nhds hx] with y hy using ih y hy
    have hdiffSum : ∀ (L : List (List (ComplexDerivativeSlot d)
          × List (ComplexDerivativeSlot d))),
        DifferentiableAt ℝ
          (fun y => (L.map fun p =>
            complexIndependentJet p.1 f y * complexIndependentJet p.2 g y).sum) x := by
      intro L
      induction L with
      | nil => simp
      | cons p L ihL =>
        have hsplit : (fun y => (((p :: L).map fun q =>
            complexIndependentJet q.1 f y * complexIndependentJet q.2 g y).sum))
            = (fun y => (complexIndependentJet p.1 f y * complexIndependentJet p.2 g y)
              + (L.map fun q =>
                complexIndependentJet q.1 f y * complexIndependentJet q.2 g y).sum) := by
          funext y
          simp [List.map_cons, List.sum_cons]
        have hT : DifferentiableAt ℝ
            (fun y => complexIndependentJet p.1 f y * complexIndependentJet p.2 g y) x :=
          ((hf p.1 x hx).mul (hg p.2 x hx))
        rw [hsplit]
        exact hT.add ihL
    have key2 : ∀ (L : List (List (ComplexDerivativeSlot d)
          × List (ComplexDerivativeSlot d))),
        fderiv ℝ (fun y => (L.map fun p =>
          complexIndependentJet p.1 f y * complexIndependentJet p.2 g y).sum) x
          (Pi.single slot.1 (if slot.2 then Complex.I else 1))
        = (L.map fun p =>
          complexIndependentJet (slot :: p.1) f x * complexIndependentJet p.2 g x
          + complexIndependentJet p.1 f x * complexIndependentJet (slot :: p.2) g x).sum := by
      intro L
      induction L with
      | nil => simp
      | cons p L ihL =>
        have hp : fderiv ℝ
            (fun y => complexIndependentJet p.1 f y * complexIndependentJet p.2 g y) x
            (Pi.single slot.1 (if slot.2 then Complex.I else 1))
            = complexIndependentJet (slot :: p.1) f x * complexIndependentJet p.2 g x
            + complexIndependentJet p.1 f x * complexIndependentJet (slot :: p.2) g x :=
          fderiv_mul_pair _ _ _ _ (hf p.1 x hx) (hg p.2 x hx)
        have hsplit : (fun y => (((p :: L).map fun q =>
            complexIndependentJet q.1 f y * complexIndependentJet q.2 g y).sum))
            = (fun y => (complexIndependentJet p.1 f y * complexIndependentJet p.2 g y)
              + (L.map fun q =>
                complexIndependentJet q.1 f y * complexIndependentJet q.2 g y).sum) := by
          funext y
          simp [List.map_cons, List.sum_cons]
        have hT : DifferentiableAt ℝ
            (fun y => complexIndependentJet p.1 f y * complexIndependentJet p.2 g y) x :=
          ((hf p.1 x hx).mul (hg p.2 x hx))
        rw [hsplit, fderiv_fun_add hT (hdiffSum L), add_apply,
          hp, ihL, List.map_cons, List.sum_cons]
    have hsplit_sum : ∀ (L : List (List (ComplexDerivativeSlot d)
          × List (ComplexDerivativeSlot d))),
        (L.map fun p =>
          complexIndependentJet (slot :: p.1) f x * complexIndependentJet p.2 g x
          + complexIndependentJet p.1 f x * complexIndependentJet (slot :: p.2) g x).sum
        = (L.map fun p => complexIndependentJet (slot :: p.1) f x
            * complexIndependentJet p.2 g x).sum
        + (L.map fun p => complexIndependentJet p.1 f x
            * complexIndependentJet (slot :: p.2) g x).sum := by
      intro L
      induction L with
      | nil => simp
      | cons p L ihL =>
        simp only [List.map_cons, List.sum_cons, ihL]
        ac_rfl
    have hcollapseF : ∀ (L : List (List (ComplexDerivativeSlot d)
          × List (ComplexDerivativeSlot d))),
        ((((L.map fun p => (slot :: p.1, p.2)).map fun p =>
          complexIndependentJet p.1 f x * complexIndependentJet p.2 g x).sum))
        = ((L.map fun p => complexIndependentJet (slot :: p.1) f x
          * complexIndependentJet p.2 g x).sum) := by
      intro L
      induction L with
      | nil => simp
      | cons p L ihL =>
        simp only [List.map_cons, List.sum_cons, ihL]
    have hcollapseG : ∀ (L : List (List (ComplexDerivativeSlot d)
          × List (ComplexDerivativeSlot d))),
        ((((L.map fun p => (p.1, slot :: p.2)).map fun p =>
          complexIndependentJet p.1 f x * complexIndependentJet p.2 g x).sum))
        = ((L.map fun p => complexIndependentJet p.1 f x
          * complexIndependentJet (slot :: p.2) g x).sum) := by
      intro L
      induction L with
      | nil => simp
      | cons p L ihL =>
        simp only [List.map_cons, List.sum_cons, ihL]
    have hbridge : ∀ (L : List (List (ComplexDerivativeSlot d)
          × List (ComplexDerivativeSlot d))),
        ((((L.map fun p => (slot :: p.1, p.2))
          ++ (L.map fun p => (p.1, slot :: p.2))).map fun p =>
          complexIndependentJet p.1 f x * complexIndependentJet p.2 g x).sum)
        = (L.map fun p =>
          complexIndependentJet (slot :: p.1) f x * complexIndependentJet p.2 g x
          + complexIndependentJet p.1 f x * complexIndependentJet (slot :: p.2) g x).sum := by
      intro L
      rw [List.map_append, List.sum_append, hcollapseF L, hcollapseG L]
      exact (hsplit_sum L).symm
    show fderiv ℝ (complexIndependentJet rest (fun z => f z * g z)) x
        (Pi.single slot.1 (if slot.2 then Complex.I else 1)) = _
    rw [hnear.fderiv_eq, key2 (wordSplits rest), hbridge (wordSplits rest)]

/-- Norm of a list sum is bounded by the sum of norms, in mapped form
(stated to avoid function-composition matching). -/
theorem norm_list_sum_le_map {α : Type*} (L : List α) (F : α → ℂ) :
    ‖(L.map F).sum‖ ≤ (L.map fun p => ‖F p‖).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact le_trans (norm_add_le _ _) (add_le_add (le_refl _) ih)

/-- Norm form of jet-add splitting (for growth transfer). -/
theorem complexIndependentJet_add_all_norm {d : ℕ} (w : List (ComplexDerivativeSlot d))
    (f g : ComplexSpace d → ℂ) (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hf : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u f) y)
    (hg : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u g) y) :
    ∀ x ∈ D, ‖complexIndependentJet w (fun z => f z + g z) x‖
      ≤ ‖complexIndependentJet w f x‖ + ‖complexIndependentJet w g x‖ := by
  intro x hx
  rw [complexIndependentJet_add_all w f g D hD hf hg x hx]
  exact norm_add_le _ _

/-- Norm form of the full Leibniz rule over the explicit `wordSplits` list:
output-jet norm is bounded by a finite uniform sum of input-jet-norm
products. -/
theorem complexIndependentJet_mul_all_norm {d : ℕ} (w : List (ComplexDerivativeSlot d))
    (f g : ComplexSpace d → ℂ) (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hf : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u f) y)
    (hg : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u g) y) :
    ∀ x ∈ D, ‖complexIndependentJet w (fun z => f z * g z) x‖
      ≤ ((wordSplits w).map fun p =>
        ‖complexIndependentJet p.1 f x‖ * ‖complexIndependentJet p.2 g x‖).sum := by
  intro x hx
  calc ‖complexIndependentJet w (fun z => f z * g z) x‖
      = ‖(((wordSplits w).map fun p =>
        complexIndependentJet p.1 f x * complexIndependentJet p.2 g x).sum)‖ := by
        rw [complexIndependentJet_mul_all_explicit w f g D hD hf hg x hx]
    _ ≤ ((wordSplits w).map fun p =>
        ‖complexIndependentJet p.1 f x * complexIndependentJet p.2 g x‖).sum :=
        norm_list_sum_le_map _ _
    _ = ((wordSplits w).map fun p =>
        ‖complexIndependentJet p.1 f x‖ * ‖complexIndependentJet p.2 g x‖).sum := by
        simp only [norm_mul]

/-- Jets of a constant function vanish at every positive-length word. -/
theorem complexIndependentJet_const {d : ℕ} (w : List (ComplexDerivativeSlot d))
    (z : ℂ) (x : ComplexSpace d) :
    w ≠ [] → complexIndependentJet w (fun _ => z) x = 0 := by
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

/-- All jet words of length at most `K`, as a finset (finite since slots are). -/
def jetWords (d K : ℕ) : Finset (List (ComplexDerivativeSlot d)) :=
  (Finset.range (K + 1)).biUnion fun n =>
    Finset.univ.image fun f : Fin n → ComplexDerivativeSlot d => List.ofFn f

/-- Membership in `jetWords` is exactly the length bound. -/
theorem mem_jetWords {d K : ℕ} {w : List (ComplexDerivativeSlot d)} :
    w ∈ jetWords d K ↔ w.length ≤ K := by
  constructor
  · intro hw
    simp only [jetWords, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_image, Finset.mem_univ, true_and] at hw
    obtain ⟨n, hn, f, rfl⟩ := hw
    rw [List.length_ofFn]
    omega
  · intro hw
    simp only [jetWords, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨w.length, by omega, (fun i : Fin w.length => w[i.val]), by simp⟩

/-- Explicit jet-growth constant (note the `2 ^ K` product-depth factor for
the uniform Leibniz term count). -/
def polyJetBoundC (K : ℕ) : PacketPolynomial s → ℝ
  | .constant z => max 1 ‖z‖
  | .input _ => 1
  | .add f g => polyJetBoundC K f + polyJetBoundC K g
  | .mul f g => (2 : ℝ) ^ K * (polyJetBoundC K f * polyJetBoundC K g)

/-- The Leibniz split list has exactly `2 ^ |w|` terms. -/
theorem wordSplits_card {d : ℕ} (w : List (ComplexDerivativeSlot d)) :
    (wordSplits w).length = 2 ^ w.length := by
  induction w with
  | nil => simp [wordSplits]
  | cons slot rest ih =>
    simp only [wordSplits, List.length_map, List.length_append, List.length_cons,
      ih, pow_succ]
    ring

/-- A list sum is bounded by length times a uniform bound. -/
theorem list_sum_le_length_mul (L : List ℝ) (B : ℝ) (h : ∀ b ∈ L, b ≤ B) :
    L.sum ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha : a ≤ B := h a List.mem_cons_self
    have hrest := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    simp only [List.sum_cons, List.length_cons] at hrest ⊢
    have hcast : ((L.length + 1 : ℕ) : ℝ) = (L.length : ℝ) + 1 := by
      push_cast
      ring
    rw [hcast, add_mul, one_mul]
    linarith [ha, hrest]

/-- Every independent jet of a `C^∞` function is `C^∞` on the same domain. -/
theorem smooth_jet_contDiffOn {d : ℕ} (F : ComplexSpace d → ℂ)
    (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F D) :
    ∀ (u : List (ComplexDerivativeSlot d)),
    ContDiffOn ℝ (⊤ : ℕ∞) (complexIndependentJet u F) D := by
  intro u
  induction u with
  | nil => exact hF
  | cons slot rest ih =>
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (complexIndependentJet rest F)) D :=
      ih.fderiv_of_isOpen hD (by simp)
    have h2 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => fderiv ℝ (complexIndependentJet rest F) x
          (Pi.single slot.1 (if slot.2 then Complex.I else 1))) D :=
      h1.clm_apply contDiffOn_const
    exact h2

/-- Every independent jet of a `C^∞` function is differentiable at every
domain point. Discharges all transfer side conditions from smoothness. -/
theorem smooth_jets_differentiable {d : ℕ} (F : ComplexSpace d → ℂ)
    (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F D) :
    ∀ (u : List (ComplexDerivativeSlot d)) (y : ComplexSpace d), y ∈ D →
    DifferentiableAt ℝ (complexIndependentJet u F) y := by
  intro u y hy
  have hC := smooth_jet_contDiffOn F D hD hF u
  have hDiffOn := hC.differentiableOn (by simp)
  exact hDiffOn.differentiableAt (hD.mem_nhds hy)

/-- Input-case Q raw evaluation from coherent input evaluations: jets are
reused from the selected input; reps are assembled across the tuple. -/
def polyRawEval_input_liftedEvaluation (i : Fin s) (sign : Bool)
    (α : PacketLabel m) {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E_domain : Fin s → Set ℂ)
    (E : ∀ j, LiftedEvaluation ((A.core j).raw sign α) (E_domain j) T.input)
    (L : Tag) (hL : ∀ j, (E j).lift = L) :
    LiftedEvaluation (polyRawEval A (.input i) sign α) (⋂ j, E_domain j)
      T.input where
  lift := L
  jet := fun word w => (E i).jet word w
  locally_represented := by
    intro z hz
    have hmem : ∀ j, z ∈ E_domain j :=
      fun j => Set.mem_iInter.mp hz j
    have hloc : ∀ j, ∃ W : Set ℂ,
        ∃ r : ((A.core j).raw sign α).Representative,
        IsOpen W ∧ z ∈ W ∧ ((A.core j).raw sign α).tag r = L ∧
        (∀ w ∈ W ∩ E_domain j, T.input w ∈ ((A.core j).raw sign α).domain r ∧
          ∀ word, (E j).jet word w
            = complexIndependentJet word
              (((A.core j).raw sign α).value r) (T.input w)) := by
      intro j
      obtain ⟨W, r, hWo, hzW, htag, hrep⟩ := (E j).locally_represented z (hmem j)
      exact ⟨W, r, hWo, hzW, htag.trans (hL j), hrep⟩
    choose W reps H using hloc
    refine ⟨⋂ j, W j, ⟨L, fun j => reps j, fun j => (H j).2.2.1⟩,
      isOpen_iInter_of_finite fun j => (H j).1,
      Set.mem_iInter.mpr fun j => (H j).2.1, rfl, fun w hw => ?_⟩
    obtain ⟨hwW, hwD⟩ := (Set.mem_inter_iff _ _ _).mp hw
    have hmemW : ∀ j, w ∈ W j := fun j => Set.mem_iInter.mp hwW j
    have hmemD : ∀ j, w ∈ E_domain j := fun j => Set.mem_iInter.mp hwD j
    refine ⟨?_, ?_⟩
    · show T.input w ∈ polyRawDomain A sign α
          ⟨L, fun j => reps j, fun j => (H j).2.2.1⟩
      simp only [polyRawDomain, Set.mem_iInter]
      intro j
      exact ((H j).2.2.2 w ⟨hmemW j, hmemD j⟩).1
    · intro word
      have hval : (polyRawEval A (PacketPolynomial.input i) sign α).value
            ⟨L, fun j => reps j, fun j => (H j).2.2.1⟩
          = ((A.core i).raw sign α).value (reps i) := funext fun y => rfl
      have hagree := ((H i).2.2.2 w ⟨hmemW i, hmemD i⟩).2 word
      rw [hval]
      exact hagree

/-- Const-case Q raw evaluation: jets are the constant/zero values, reps are
assembled across the tuple as in the input case. -/
def polyRawConst_liftedEvaluation (z : ℂ) (sign : Bool)
    (α : PacketLabel m) {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E_domain : Fin s → Set ℂ)
    (E : ∀ j, LiftedEvaluation ((A.core j).raw sign α) (E_domain j) T.input)
    (L : Tag) (hL : ∀ j, (E j).lift = L) :
    LiftedEvaluation (polyRawConst A z sign α) (⋂ j, E_domain j) T.input where
  lift := L
  jet := fun word w => if word = [] then (if α.2 = 0 then z else 0) else 0
  locally_represented := by
    intro q hq
    have hmem : ∀ j, q ∈ E_domain j :=
      fun j => Set.mem_iInter.mp hq j
    have hloc : ∀ j, ∃ W : Set ℂ,
        ∃ r : ((A.core j).raw sign α).Representative,
        IsOpen W ∧ q ∈ W ∧ ((A.core j).raw sign α).tag r = L ∧
        (∀ w ∈ W ∩ E_domain j, T.input w ∈ ((A.core j).raw sign α).domain r ∧
          ∀ word, (E j).jet word w
            = complexIndependentJet word
              (((A.core j).raw sign α).value r) (T.input w)) := by
      intro j
      obtain ⟨W, r, hWo, hzW, htag, hrep⟩ := (E j).locally_represented q (hmem j)
      exact ⟨W, r, hWo, hzW, htag.trans (hL j), hrep⟩
    choose W reps H using hloc
    refine ⟨⋂ j, W j, ⟨L, fun j => reps j, fun j => (H j).2.2.1⟩,
      isOpen_iInter_of_finite fun j => (H j).1,
      Set.mem_iInter.mpr fun j => (H j).2.1, rfl, fun w hw => ?_⟩
    obtain ⟨hwW, hwD⟩ := (Set.mem_inter_iff _ _ _).mp hw
    have hmemW : ∀ j, w ∈ W j := fun j => Set.mem_iInter.mp hwW j
    have hmemD : ∀ j, w ∈ E_domain j := fun j => Set.mem_iInter.mp hwD j
    refine ⟨?_, ?_⟩
    · show T.input w ∈ polyRawDomain A sign α
          ⟨L, fun j => reps j, fun j => (H j).2.2.1⟩
      simp only [polyRawDomain, Set.mem_iInter]
      intro j
      exact ((H j).2.2.2 w ⟨hmemW j, hmemD j⟩).1
    · intro word
      have hfun : (polyRawConst A z sign α).value
            ⟨L, fun j => reps j, fun j => (H j).2.2.1⟩
          = fun _ => (if α.2 = 0 then z else 0) := rfl
      by_cases hnil : word = []
      · subst hnil
        rfl
      · rw [hfun]
        simp only [hnil, ite_false]
        exact (complexIndependentJet_const word _ _ hnil).symm

/-- Add-case evaluation: sums of sub-evaluations with a common lift,
jets split by the exact add rule. -/
def liftedAdd_liftedEvaluation (FF GG : LiftedFunction Tag (n + k))
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (DF DG : Set ℂ)
    (EF : LiftedEvaluation FF DF T.input) (EG : LiftedEvaluation GG DG T.input)
    (hL : EF.lift = EG.lift) :
    LiftedEvaluation (liftedAdd FF GG) (DF ∩ DG) T.input where
  lift := EF.lift
  jet := fun word w => EF.jet word w + EG.jet word w
  locally_represented := by
    intro z hz
    obtain ⟨hzF, hzG⟩ := (Set.mem_inter_iff _ _ _).mp hz
    obtain ⟨WF, rF, hWoF, hzWF, htagF, hrepF⟩ := EF.locally_represented z hzF
    obtain ⟨WG, rG, hWoG, hzWG, htagG, hrepG⟩ := EG.locally_represented z hzG
    refine ⟨WF ∩ WG, ⟨EF.lift, rF, rG, htagF, htagG.trans hL.symm⟩,
      hWoF.inter hWoG,
      (Set.mem_inter_iff _ _ _).mpr ⟨hzWF, hzWG⟩, rfl, fun w hw => ?_⟩
    obtain ⟨hwW, hwD⟩ := (Set.mem_inter_iff _ _ _).mp hw
    obtain ⟨hwWF, hwWG⟩ := (Set.mem_inter_iff _ _ _).mp hwW
    obtain ⟨hwDF, hwDG⟩ := (Set.mem_inter_iff _ _ _).mp hwD
    have hDopen : IsOpen (FF.domain rF ∩ GG.domain rG) :=
      (FF.domain_open rF).inter (GG.domain_open rG)
    have hDF : ∀ (u : List (ComplexDerivativeSlot (n + k)))
        (y : ComplexSpace (n + k)), y ∈ FF.domain rF ∩ GG.domain rG →
        DifferentiableAt ℝ (complexIndependentJet u (FF.value rF)) y :=
      fun u y hy => smooth_jets_differentiable _ _ hDopen
        (((FF.smooth rF)).mono Set.inter_subset_left) u y hy
    have hDG : ∀ (u : List (ComplexDerivativeSlot (n + k)))
        (y : ComplexSpace (n + k)), y ∈ FF.domain rF ∩ GG.domain rG →
        DifferentiableAt ℝ (complexIndependentJet u (GG.value rG)) y :=
      fun u y hy => smooth_jets_differentiable _ _ hDopen
        (((GG.smooth rG)).mono Set.inter_subset_right) u y hy
    have hFmem : T.input w ∈ FF.domain rF := (hrepF w ⟨hwWF, hwDF⟩).1
    have hGmem : T.input w ∈ GG.domain rG := (hrepG w ⟨hwWG, hwDG⟩).1
    have hmemD : T.input w ∈ FF.domain rF ∩ GG.domain rG :=
      (Set.mem_inter_iff _ _ _).mpr ⟨hFmem, hGmem⟩
    refine ⟨?_, ?_⟩
    · show T.input w ∈ (liftedAdd FF GG).domain
          ⟨EF.lift, rF, rG, htagF, htagG.trans hL.symm⟩
      exact hmemD
    · intro word
      have hval : (liftedAdd FF GG).value
            ⟨EF.lift, rF, rG, htagF, htagG.trans hL.symm⟩
          = (fun y => FF.value rF y + GG.value rG y) := rfl
      have hFjet := (hrepF w ⟨hwWF, hwDF⟩).2 word
      have hGjet := (hrepG w ⟨hwWG, hwDG⟩).2 word
      have hadd := complexIndependentJet_add_all word (FF.value rF) (GG.value rG)
        _ hDopen hDF hDG (T.input w) hmemD
      rw [hval]
      rw [hadd]
      exact congrArg₂ (· + ·) hFjet hGjet

/-- Restrict an evaluation to a smaller domain (reps and jets unchanged). -/
def liftedEvaluation_restrict {d : ℕ} {g : LiftedFunction Tag d}
    {D D' : Set ℂ} {input : ℂ → ComplexSpace d}
    (E : LiftedEvaluation g D input) (hsub : D' ⊆ D) :
    LiftedEvaluation g D' input where
  lift := E.lift
  jet := E.jet
  locally_represented := by
    intro z hz
    obtain ⟨W, r, hWo, hzW, htag, hrep⟩ := E.locally_represented z (hsub hz)
    exact ⟨W, r, hWo, hzW, htag,
      fun w hw => hrep w ⟨hw.1, hsub hw.2⟩⟩

/-- Leibniz split pairs are sublists of the word. -/
theorem wordSplits_sublist {d : ℕ} (w : List (ComplexDerivativeSlot d)) :
    ∀ p ∈ wordSplits w,
      List.Sublist p.1 w ∧ List.Sublist p.2 w := by
  induction w with
  | nil =>
    intro p hp
    simp only [wordSplits, List.mem_singleton] at hp
    subst hp
    exact ⟨List.Sublist.refl _, List.Sublist.refl _⟩
  | cons slot rest ih =>
    intro p hp
    simp only [wordSplits, List.mem_append, List.mem_map] at hp
    obtain (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) := hp
    · have hq := ih q hq
      exact ⟨hq.1.cons_cons slot, hq.2.cons slot⟩
    · have hq := ih q hq
      exact ⟨hq.1.cons slot, hq.2.cons_cons slot⟩

/-- Jets distribute over finite sums on an open domain. -/
theorem complexIndependentJet_finsum {d : ℕ} {ι : Type*}
    (S : Finset ι) (F : ι → ComplexSpace d → ℂ)
    (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hF : ∀ p ∈ S, ∀ (u : List (ComplexDerivativeSlot d)) (y : ComplexSpace d),
      y ∈ D → DifferentiableAt ℝ (complexIndependentJet u (F p)) y) :
    ∀ (w : List (ComplexDerivativeSlot d)) (x : ComplexSpace d), x ∈ D →
    complexIndependentJet w (fun y => ∑ p ∈ S, F p y) x
      = ∑ p ∈ S, complexIndependentJet w (F p) x := by
  intro w
  induction w with
  | nil =>
    intro x _
    rfl
  | cons slot rest ih =>
    intro x hx
    have hnear : complexIndependentJet rest (fun y => ∑ p ∈ S, F p y)
        =ᶠ[𝓝 x] fun y => ∑ p ∈ S, complexIndependentJet rest (F p) y := by
      filter_upwards [hD.mem_nhds hx] with y hy
      exact ih y hy
    have hdiff : ∀ p ∈ S, DifferentiableAt ℝ
        (complexIndependentJet rest (F p)) x :=
      fun p hp => hF p hp rest x hx
    show fderiv ℝ (complexIndependentJet rest (fun y => ∑ p ∈ S, F p y)) x
        (Pi.single slot.1 (if slot.2 then Complex.I else 1))
      = ∑ p ∈ S, fderiv ℝ (complexIndependentJet rest (F p)) x
        (Pi.single slot.1 (if slot.2 then Complex.I else 1))
    rw [hnear.fderiv_eq, fderiv_fun_sum hdiff]
    exact sum_apply _ _ _

/-- Norm form of finite-sum jet splitting. -/
theorem complexIndependentJet_finsum_norm {d : ℕ} {ι : Type*}
    (S : Finset ι) (F : ι → ComplexSpace d → ℂ)
    (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hF : ∀ p ∈ S, ∀ (u : List (ComplexDerivativeSlot d)) (y : ComplexSpace d),
      y ∈ D → DifferentiableAt ℝ (complexIndependentJet u (F p)) y) :
    ∀ (w : List (ComplexDerivativeSlot d)) (x : ComplexSpace d), x ∈ D →
    ‖complexIndependentJet w (fun y => ∑ p ∈ S, F p y) x‖
      ≤ ∑ p ∈ S, ‖complexIndependentJet w (F p) x‖ := by
  intro w x hx
  have hident := complexIndependentJet_finsum S F D hD hF w x hx
  rw [hident]
  exact norm_sum_le S _

/-- Logarithm splits over `max` for positive arguments. -/
theorem log_max_eq {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    Real.log (max X Y) = max (Real.log X) (Real.log Y) := by
  rcases le_total X Y with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log hX h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log hY h)]

/-- `logPlusNorm` of a sum is controlled by the summands plus `log 2`. -/
theorem logPlusNorm_add_le (a b : ℂ) :
    logPlusNorm (a + b) ≤ Real.log 2
      + max (logPlusNorm a) (logPlusNorm b) := by
  have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have hMge : (1 : ℝ) ≤ max (max 1 ‖a‖) (max 1 ‖b‖) :=
    le_trans (le_max_left 1 ‖a‖) (le_max_left _ _)
  have hbound : max 1 ‖a + b‖ ≤ 2 * max (max 1 ‖a‖) (max 1 ‖b‖) := by
    apply max_le _ _
    · linarith
    · have e1 : ‖a‖ ≤ max (max 1 ‖a‖) (max 1 ‖b‖) :=
        le_trans (le_max_right 1 ‖a‖) (le_max_left _ _)
      have e2 : ‖b‖ ≤ max (max 1 ‖a‖) (max 1 ‖b‖) :=
        le_trans (le_max_right 1 ‖b‖) (le_max_right _ _)
      linarith [h1]
  have hpos : (0 : ℝ) < max 1 ‖a + b‖ := by
    linarith [le_max_left (1 : ℝ) ‖a + b‖]
  have hMpos : (0 : ℝ) < max (max 1 ‖a‖) (max 1 ‖b‖) := by linarith [hMge]
  have hlog : Real.log (max 1 ‖a + b‖)
      ≤ Real.log (2 * max (max 1 ‖a‖) (max 1 ‖b‖)) :=
    Real.log_le_log hpos hbound
  have hexpand : Real.log (2 * max (max 1 ‖a‖) (max 1 ‖b‖))
      = Real.log 2 + max (logPlusNorm a) (logPlusNorm b) := by
    have ha : (0 : ℝ) < max 1 ‖a‖ := by
      linarith [le_max_left (1 : ℝ) ‖a‖]
    have hb : (0 : ℝ) < max 1 ‖b‖ := by
      linarith [le_max_left (1 : ℝ) ‖b‖]
    have e1 : logPlusNorm a = Real.log (max 1 ‖a‖) := rfl
    have e2 : logPlusNorm b = Real.log (max 1 ‖b‖) := rfl
    rw [Real.log_mul (by norm_num) (ne_of_gt hMpos),
      log_max_eq ha hb, e1, e2]
  show Real.log (max 1 ‖a + b‖) ≤ _
  exact hlog.trans hexpand.le

/-- `logPlusNorm` of a product splits additively. -/
theorem logPlusNorm_mul_le (a b : ℂ) :
    logPlusNorm (a * b) ≤ logPlusNorm a + logPlusNorm b := by
  have h1 : max 1 ‖a * b‖ ≤ max 1 ‖a‖ * max 1 ‖b‖ := by
    rcases le_total (1 : ℝ) ‖a * b‖ with h | h
    · rw [max_eq_right h, norm_mul]
      exact mul_le_mul (le_max_right 1 _) (le_max_right 1 _) (norm_nonneg _)
        (by linarith [le_max_left (1 : ℝ) ‖a‖])
    · rw [max_eq_left h]
      have g1 : (1 : ℝ) ≤ max 1 ‖a‖ := le_max_left 1 ‖a‖
      have g2 : (1 : ℝ) ≤ max 1 ‖b‖ := le_max_left 1 ‖b‖
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ max 1 ‖a‖ * max 1 ‖b‖ :=
          mul_le_mul g1 g2 (by norm_num) (by linarith)
  have hpos : (0 : ℝ) < max 1 ‖a * b‖ := by
    linarith [le_max_left (1 : ℝ) ‖a * b‖]
  calc logPlusNorm (a * b) = Real.log (max 1 ‖a * b‖) := rfl
    _ ≤ Real.log (max 1 ‖a‖ * max 1 ‖b‖) := Real.log_le_log hpos h1
    _ = logPlusNorm a + logPlusNorm b := by
        have ha : (0 : ℝ) < max 1 ‖a‖ := by
          linarith [le_max_left (1 : ℝ) ‖a‖]
        have hb : (0 : ℝ) < max 1 ‖b‖ := by
          linarith [le_max_left (1 : ℝ) ‖b‖]
        have e1 : logPlusNorm a = Real.log (max 1 ‖a‖) := rfl
        have e2 : logPlusNorm b = Real.log (max 1 ‖b‖) := rfl
        rw [Real.log_mul (ne_of_gt ha) (ne_of_gt hb), e1, e2]

/-- `logPlusNorm` of a finite sum: at most `|S| * log 2` plus the sum of the
parts (induction via the two-term rule). -/
theorem logPlusNorm_sum_le {ι : Type*} (S : Finset ι) (X : ι → ℂ) :
    logPlusNorm (∑ p ∈ S, X p)
      ≤ (S.card : ℝ) * Real.log 2 + ∑ p ∈ S, logPlusNorm (X p) := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul,
      add_zero, logPlusNorm, norm_zero, max_eq_left zero_le_one, Real.log_one,
      le_refl]
  · intro a s has ih
    have hadd := logPlusNorm_add_le (X a) (∑ p ∈ s, X p)
    have hmax : max (logPlusNorm (X a)) (logPlusNorm (∑ p ∈ s, X p))
        ≤ logPlusNorm (X a) + logPlusNorm (∑ p ∈ s, X p) := by
      rcases le_total (logPlusNorm (X a)) (logPlusNorm (∑ p ∈ s, X p)) with
        hle | hle
      · rw [max_eq_right hle]
        linarith [logPlusNorm_nonneg (X a)]
      · rw [max_eq_left hle]
        linarith [logPlusNorm_nonneg (∑ p ∈ s, X p)]
    have hcard : (((insert a s).card : ℕ) : ℝ) = (s.card : ℝ) + 1 := by
      rw [Finset.card_insert_of_notMem has]
      push_cast
      ring
    rw [Finset.sum_insert has, Finset.sum_insert has, hcard, add_mul, one_mul]
    have hstep : logPlusNorm (X a + ∑ p ∈ s, X p)
        ≤ Real.log 2 + (logPlusNorm (X a) + logPlusNorm (∑ p ∈ s, X p)) := by
      linarith [hadd, hmax]
    have hih : logPlusNorm (∑ p ∈ s, X p)
        ≤ (s.card : ℝ) * Real.log 2 + ∑ p ∈ s, logPlusNorm (X p) := ih
    linarith [hstep, hih]

/-- `logPlusNorm` of a list sum. -/
theorem logPlusNorm_listSum_le (l : List ℂ) :
    logPlusNorm l.sum
      ≤ (l.length : ℝ) * Real.log 2 + (l.map logPlusNorm).sum := by
  induction l with
  | nil =>
    simp only [List.sum_nil, List.length_nil, Nat.cast_zero, zero_mul,
      List.map_nil, List.sum_nil, add_zero, logPlusNorm, norm_zero,
      max_eq_left zero_le_one, Real.log_one, le_refl]
  | cons a l ih =>
    have hadd := logPlusNorm_add_le a l.sum
    have hmax : max (logPlusNorm a) (logPlusNorm l.sum)
        ≤ logPlusNorm a + logPlusNorm l.sum := by
      rcases le_total (logPlusNorm a) (logPlusNorm l.sum) with hle | hle
      · rw [max_eq_right hle]
        linarith [logPlusNorm_nonneg a]
      · rw [max_eq_left hle]
        linarith [logPlusNorm_nonneg l.sum]
    have hcard : (((a :: l).length : ℕ) : ℝ) = (l.length : ℝ) + 1 := by
      simp only [List.length_cons]
      push_cast
      ring
    simp only [List.sum_cons, List.map_cons, List.sum_cons] at ih ⊢
    have hstep : logPlusNorm (a + l.sum)
        ≤ Real.log 2 + (logPlusNorm a + logPlusNorm l.sum) := by
      linarith [hadd, hmax]
    rw [hcard, add_mul, one_mul]
    linarith [hstep, ih]

/-- Termwise comparison of mapped list sums. -/
theorem list_sum_le_sum_map {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a List.mem_cons_self)
      (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))

/-- Log form of finite-sum-of-products jet splitting: affine in the input
log-bounds (the estimate actually consumed by `raw_growth`). -/
theorem jet_finset_sum_mul_logLe {d : ℕ} {ι : Type*}
    (S : Finset ι) (F G : ι → ComplexSpace d → ℂ)
    (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hF : ∀ p ∈ S, ∀ (u : List (ComplexDerivativeSlot d)) (y : ComplexSpace d),
      y ∈ D → DifferentiableAt ℝ (complexIndependentJet u (F p)) y)
    (hG : ∀ p ∈ S, ∀ (u : List (ComplexDerivativeSlot d)) (y : ComplexSpace d),
      y ∈ D → DifferentiableAt ℝ (complexIndependentJet u (G p)) y)
    (w : List (ComplexDerivativeSlot d)) (x : ComplexSpace d) (hx : x ∈ D) :
    logPlusNorm (complexIndependentJet w (fun y => ∑ p ∈ S, F p y * G p y) x)
      ≤ (S.card : ℝ) * Real.log 2
        + ∑ p ∈ S, (((wordSplits w).length : ℝ) * Real.log 2
          + ((wordSplits w).map fun q =>
            logPlusNorm (complexIndependentJet q.1 (F p) x)
              + logPlusNorm (complexIndependentJet q.2 (G p) x)).sum) := by
  have hsum : ∀ p ∈ S, ∀ (u : List (ComplexDerivativeSlot d)) (y : ComplexSpace d),
      y ∈ D → DifferentiableAt ℝ
        (complexIndependentJet u (fun z => F p z * G p z)) y := by
    intro p hp u y hy
    have hident : ∀ z ∈ D, complexIndependentJet u (fun w => F p w * G p w) z
        = (((wordSplits u).map fun q =>
          complexIndependentJet q.1 (F p) z
          * complexIndependentJet q.2 (G p) z).sum) :=
      fun z hz => complexIndependentJet_mul_all_explicit u (F p) (G p) D hD
        (hF p hp) (hG p hp) z hz
    have hdiff : DifferentiableAt ℝ (fun z => (((wordSplits u).map fun q =>
        complexIndependentJet q.1 (F p) z
        * complexIndependentJet q.2 (G p) z).sum)) y :=
      differentiableAt_list_sum_indexed (wordSplits u) (fun q =>
        (fun z => complexIndependentJet q.1 (F p) z
          * complexIndependentJet q.2 (G p) z)) y (by
        intro a ha
        exact ((hF p hp a.1 y hy).mul (hG p hp a.2 y hy)))
    have hnear : (fun z => complexIndependentJet u (fun w => F p w * G p w) z)
        =ᶠ[𝓝 y] (fun z => (((wordSplits u).map fun q =>
          complexIndependentJet q.1 (F p) z
          * complexIndependentJet q.2 (G p) z).sum)) := by
      filter_upwards [hD.mem_nhds hy] with z hz using hident z hz
    exact hdiff.congr_of_eventuallyEq hnear
  have hident := complexIndependentJet_finsum S
    (fun p y => F p y * G p y) D hD hsum w x hx
  have hterm : ∀ p ∈ S,
      logPlusNorm (complexIndependentJet w (fun y => F p y * G p y) x)
        ≤ ((wordSplits w).length : ℝ) * Real.log 2
          + ((wordSplits w).map fun q =>
            logPlusNorm (complexIndependentJet q.1 (F p) x)
              + logPlusNorm (complexIndependentJet q.2 (G p) x)).sum := by
    intro p hp
    have hexp := complexIndependentJet_mul_all_explicit w (F p) (G p) D hD
      (hF p hp) (hG p hp) x hx
    have hmap : ((((wordSplits w).map fun q =>
        complexIndependentJet q.1 (F p) x * complexIndependentJet q.2 (G p) x).map
        logPlusNorm).sum)
        = (((wordSplits w).map fun q =>
          logPlusNorm (complexIndependentJet q.1 (F p) x
            * complexIndependentJet q.2 (G p) x)).sum) := by
      rw [List.map_map]
      congr 1
    have hlen : ((((wordSplits w).map fun q =>
        complexIndependentJet q.1 (F p) x * complexIndependentJet q.2 (G p) x)).length : ℕ)
        = (wordSplits w).length := List.length_map _
    have hlist := logPlusNorm_listSum_le ((wordSplits w).map fun q =>
      complexIndependentJet q.1 (F p) x * complexIndependentJet q.2 (G p) x)
    rw [hexp]
    rw [hmap, hlen] at hlist
    refine hlist.trans ?_
    exact add_le_add le_rfl (list_sum_le_sum_map _ _ _ (fun q _ =>
      logPlusNorm_mul_le (complexIndependentJet q.1 (F p) x)
        (complexIndependentJet q.2 (G p) x)))
  calc logPlusNorm (complexIndependentJet w (fun y => ∑ p ∈ S, F p y * G p y) x)
        = logPlusNorm
          (∑ p ∈ S, complexIndependentJet w (fun y => F p y * G p y) x) := by
          rw [hident]
      _ ≤ (S.card : ℝ) * Real.log 2
          + ∑ p ∈ S, logPlusNorm
            (complexIndependentJet w (fun y => F p y * G p y) x) :=
          logPlusNorm_sum_le S _
      _ ≤ (S.card : ℝ) * Real.log 2
          + ∑ p ∈ S, (((wordSplits w).length : ℝ) * Real.log 2
            + ((wordSplits w).map fun q =>
              logPlusNorm (complexIndependentJet q.1 (F p) x)
                + logPlusNorm (complexIndependentJet q.2 (G p) x)).sum) := by
          apply add_le_add le_rfl
          exact Finset.sum_le_sum (fun p hp => hterm p hp)

/-- Log bound for raw-product (fiber-sum) evaluation jets in terms of the
factor evaluation jets (affine mul-case input for `raw_growth`). -/
theorem rawProductEvaluation_jet_logLe
    {A B : RawCoefficientFamily Tag m n k b} (sign : Bool)
    (d : Fin (m + 1)) (μ : Space d.val) (D : Set ℂ)
    (input : ℂ → ComplexSpace (n + k)) (lift : Tag)
    (left : ∀ p : RawProductIndex A B sign d μ,
      LiftedEvaluation (A.raw sign ⟨d, p.val.1⟩) D input)
    (right : ∀ p : RawProductIndex A B sign d μ,
      LiftedEvaluation (B.raw sign ⟨d, p.val.2⟩) D input)
    (hleft : ∀ p, (left p).lift = lift) (hright : ∀ p, (right p).lift = lift)
    (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ) (hz : z ∈ D) :
    logPlusNorm ((rawProductEvaluation A B sign d μ D input lift left right hleft hright).jet
      w z)
      ≤ ((Finset.univ : Finset (RawProductIndex A B sign d μ)).card : ℝ)
          * Real.log 2
        + ∑ p ∈ (Finset.univ : Finset (RawProductIndex A B sign d μ)),
          (((wordSplits w).length : ℝ) * Real.log 2
            + ((wordSplits w).map fun q =>
              logPlusNorm ((left p).jet q.1 z)
                + logPlusNorm ((right p).jet q.2 z)).sum) := by
  classical
  set E := rawProductEvaluation A B sign d μ D input lift left right hleft hright with hE
  have hElift : E.lift = lift := rfl
  obtain ⟨W, R, _, hzW, htagR, hrepR⟩ := E.locally_represented z hz
  obtain ⟨hzdom, hjetR⟩ := hrepR z ⟨hzW, hz⟩
  set F : RawProductIndex A B sign d μ → ComplexSpace (n + k) → ℂ :=
    fun p y => (A.raw sign ⟨d, p.val.1⟩).value (R.left p) y with hFdef
  set G : RawProductIndex A B sign d μ → ComplexSpace (n + k) → ℂ :=
    fun p y => (B.raw sign ⟨d, p.val.2⟩).value (R.right p) y with hGdef
  have hval : RawProductRepresentative.value R
      = fun y => ∑ p : RawProductIndex A B sign d μ, F p y * G p y := rfl
  have hRopen : IsOpen R.domain := R.domain_open
  have hzdomR : input z ∈ R.domain := hzdom
  have hRlift : R.lift = E.lift := htagR
  have hFsmooth : ∀ p : RawProductIndex A B sign d μ,
      ContDiffOn ℝ (⊤ : ℕ∞) (F p) R.domain := by
    intro p
    exact (((A.raw sign ⟨d, p.val.1⟩).smooth (R.left p)).mono
      (fun x hx => ((R.mem_domain x).mp hx p).1))
  have hGsmooth : ∀ p : RawProductIndex A B sign d μ,
      ContDiffOn ℝ (⊤ : ℕ∞) (G p) R.domain := by
    intro p
    exact (((B.raw sign ⟨d, p.val.2⟩).smooth (R.right p)).mono
      (fun x hx => ((R.mem_domain x).mp hx p).2))
  have hFdiff : ∀ (p : RawProductIndex A B sign d μ)
      (u : List (ComplexDerivativeSlot (n + k))) (y : ComplexSpace (n + k)),
      y ∈ R.domain → DifferentiableAt ℝ (complexIndependentJet u (F p)) y :=
    fun p u y hy => smooth_jets_differentiable _ _ hRopen (hFsmooth p) u y hy
  have hGdiff : ∀ (p : RawProductIndex A B sign d μ)
      (u : List (ComplexDerivativeSlot (n + k))) (y : ComplexSpace (n + k)),
      y ∈ R.domain → DifferentiableAt ℝ (complexIndependentJet u (G p)) y :=
    fun p u y hy => smooth_jets_differentiable _ _ hRopen (hGsmooth p) u y hy
  have hmain := jet_finset_sum_mul_logLe
    (Finset.univ : Finset (RawProductIndex A B sign d μ))
    F G R.domain hRopen (fun p _ => hFdiff p) (fun p _ => hGdiff p)
    w (input z) hzdomR
  have hagreeL : ∀ (p : RawProductIndex A B sign d μ)
      (u : List (ComplexDerivativeSlot (n + k))),
      complexIndependentJet u (F p) (input z) = (left p).jet u z := by
    intro p u
    obtain ⟨WL, rL, _, hzWL, htagL, hrepL⟩ := (left p).locally_represented z hz
    obtain ⟨hzdomL, hjetL⟩ := hrepL z ⟨hzWL, hz⟩
    have hmemL : input z ∈ (A.raw sign ⟨d, p.val.1⟩).domain (R.left p) :=
      ((R.mem_domain (input z)).mp hzdomR p).1
    have e1 : (left p).jet u z
        = complexIndependentJet u ((A.raw sign ⟨d, p.val.1⟩).value rL) (input z) :=
      hjetL u
    have e2 : complexIndependentJet u (F p) (input z)
        = complexIndependentJet u ((A.raw sign ⟨d, p.val.1⟩).value rL) (input z) :=
      representative_jet_eq _ ⟨R.left p, hmemL, (R.left_lift p).trans hRlift⟩
        ⟨rL, hzdomL, htagL.trans ((hleft p).trans hElift.symm)⟩ u
    exact e2.trans e1.symm
  have hagreeR : ∀ (p : RawProductIndex A B sign d μ)
      (u : List (ComplexDerivativeSlot (n + k))),
      complexIndependentJet u (G p) (input z) = (right p).jet u z := by
    intro p u
    obtain ⟨WR, rR, _, hzWR, htagR', hrepR'⟩ := (right p).locally_represented z hz
    obtain ⟨hzdomR', hjetR'⟩ := hrepR' z ⟨hzWR, hz⟩
    have hmemR : input z ∈ (B.raw sign ⟨d, p.val.2⟩).domain (R.right p) :=
      ((R.mem_domain (input z)).mp hzdomR p).2
    have e1 : (right p).jet u z
        = complexIndependentJet u ((B.raw sign ⟨d, p.val.2⟩).value rR) (input z) :=
      hjetR' u
    have e2 : complexIndependentJet u (G p) (input z)
        = complexIndependentJet u ((B.raw sign ⟨d, p.val.2⟩).value rR) (input z) :=
      representative_jet_eq _ ⟨R.right p, hmemR, (R.right_lift p).trans hRlift⟩
        ⟨rR, hzdomR', htagR'.trans ((hright p).trans hElift.symm)⟩ u
    exact e2.trans e1.symm
  have hLHS : logPlusNorm (E.jet w z)
      = logPlusNorm (complexIndependentJet w
        (fun y => ∑ p : RawProductIndex A B sign d μ, F p y * G p y)
        (input z)) := by
    have h : E.jet w z
        = complexIndependentJet w (RawProductRepresentative.value R) (input z) :=
      hjetR w
    rw [hval] at h
    exact congrArg logPlusNorm h
  have hfin : (fun y => ∑ p : RawProductIndex A B sign d μ, F p y * G p y)
      = (fun y => ∑ p ∈ (Finset.univ : Finset (RawProductIndex A B sign d μ)),
        F p y * G p y) := rfl
  rw [hLHS, hfin]
  refine hmain.trans (add_le_add le_rfl ?_)
  refine Finset.sum_le_sum (fun p _ => le_of_eq ?_)
  simp only [hagreeL, hagreeR]

/-- Log-bound constants for Q raw jets by recursion (affine `raw_growth`
assembly: 04-calculus.tex:245–313). -/
def polyRawLogBound (Blin Nf Ns : ℝ) : PacketPolynomial s → ℝ
  | .constant c => logPlusNorm c
  | .input _ => Blin
  | .add f g => Real.log 2 + polyRawLogBound Blin Nf Ns f
      + polyRawLogBound Blin Nf Ns g
  | .mul f g => Nf * Real.log 2
      + Nf * (Ns * Real.log 2
        + Ns * (polyRawLogBound Blin Nf Ns f + polyRawLogBound Blin Nf Ns g))

theorem polyRawLogBound_nonneg (Blin Nf Ns : ℝ)
    (hBin : 0 ≤ Blin) (hNf : 0 ≤ Nf) (hNs : 0 ≤ Ns) :
    ∀ p : PacketPolynomial s, 0 ≤ polyRawLogBound Blin Nf Ns p := by
  intro p
  induction p with
  | constant c =>
    simp only [polyRawLogBound]
    exact logPlusNorm_nonneg c
  | input _ =>
    simp only [polyRawLogBound]
    exact hBin
  | add f g ihf ihg =>
    simp only [polyRawLogBound]
    exact add_nonneg (add_nonneg real_log_two_nonneg ihf) ihg
  | mul f g ihf ihg =>
    simp only [polyRawLogBound]
    exact add_nonneg (mul_nonneg hNf real_log_two_nonneg)
      (mul_nonneg hNf (add_nonneg (mul_nonneg hNs real_log_two_nonneg)
        (mul_nonneg hNs (add_nonneg ihf ihg))))

theorem polyRawLogBound_affine (Blin A₁ A₀ Nf Ns S : ℝ)
    (hNf0 : 0 ≤ Nf) (hNs0 : 0 ≤ Ns) (hBin : Blin ≤ A₁ * S + A₀)
    (p : PacketPolynomial s) :
    polyRawLogBound Blin Nf Ns p
      ≤ polyRawLogCoeff₁ A₁ Nf Ns p * S + polyRawLogCoeff₀ A₁ A₀ Nf Ns p := by
  induction p with
  | constant c =>
    simpa only [polyRawLogBound, polyRawLogCoeff₁, polyRawLogCoeff₀,
      zero_mul, zero_add] using le_rfl
  | input _ =>
    simpa only [polyRawLogBound, polyRawLogCoeff₁, polyRawLogCoeff₀] using hBin
  | add f g ihf ihg =>
    simp only [polyRawLogBound, polyRawLogCoeff₁, polyRawLogCoeff₀]
    linarith [ihf, ihg]
  | mul f g ihf ihg =>
    simp only [polyRawLogBound, polyRawLogCoeff₁, polyRawLogCoeff₀]
    nlinarith [mul_nonneg hNf0 hNs0, ihf, ihg]

/-- Two evaluations of one lifted function agree on jets where their
lifts and inputs agree (both equal the representative jet). -/
theorem liftedEvaluation_jet_agree {Tag : Type} {d : ℕ}
    {g : LiftedFunction Tag d} {D₁ D₂ : Set ℂ} {I₁ I₂ : ℂ → ComplexSpace d}
    (E₁ : LiftedEvaluation g D₁ I₁) (E₂ : LiftedEvaluation g D₂ I₂)
    (hL : E₁.lift = E₂.lift) (hI : I₁ = I₂)
    (z : ℂ) (hz₁ : z ∈ D₁) (hz₂ : z ∈ D₂)
    (word : List (ComplexDerivativeSlot d)) :
    E₁.jet word z = E₂.jet word z := by
  subst hI
  obtain ⟨W, s, hWo, hzW, htag, hlocal⟩ := E₁.locally_represented z hz₁
  let hr : RepresentativeAt g E₁.lift (I₁ z) :=
    ⟨s, (hlocal z ⟨hzW, hz₁⟩).1, htag⟩
  let hr2 : RepresentativeAt g E₂.lift (I₁ z) :=
    ⟨s, (hlocal z ⟨hzW, hz₁⟩).1, htag.trans hL⟩
  let hr2' : RepresentativeAt g E₁.lift (I₁ z) :=
    ⟨s, (hlocal z ⟨hzW, hz₁⟩).1, htag⟩
  have e1 := evaluation_jet_at_representative E₁ hz₁ hr word
  have e2 := evaluation_jet_at_representative E₂ hz₂ hr2 word
  exact e1.trans ((representative_jet_eq g hr hr2' word).trans e2.symm)

/-- Jet agreement across propositionally equal lifted functions (e.g. tuple
logarithms vs ambient logarithms via `PacketTuple.logarithm`). -/
theorem liftedEvaluation_jet_agree_fun {Tag : Type} {d : ℕ}
    {g₁ g₂ : LiftedFunction Tag d} {D₁ D₂ : Set ℂ} {I₁ I₂ : ℂ → ComplexSpace d}
    (hfun : g₁ = g₂) (E₁ : LiftedEvaluation g₁ D₁ I₁) (E₂ : LiftedEvaluation g₂ D₂ I₂)
    (hL : E₁.lift = E₂.lift) (hI : I₁ = I₂)
    (z : ℂ) (hz₁ : z ∈ D₁) (hz₂ : z ∈ D₂)
    (word : List (ComplexDerivativeSlot d)) :
    E₁.jet word z = E₂.jet word z := by
  subst hfun
  exact liftedEvaluation_jet_agree E₁ E₂ hL hI z hz₁ hz₂ word

/-- Factoring a constant out of a mapped list sum. -/
theorem list_sum_map_mul_left {α : Type*} (l : List α) (a : ℂ) (f : α → ℂ) :
    ((l.map fun v => a * f v).sum) = a * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [mul_add, ih]

/-- Factoring a constant on the right out of a mapped list sum. -/
theorem list_sum_map_mul_right {α : Type*} (l : List α) (f : α → ℂ) (b : ℂ) :
    ((l.map f).sum) * b = ((l.map fun v => f v * b).sum) := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [add_mul, ih]

/-- Pointwise-equal mapped sums are equal. -/
theorem list_sum_congr {α β : Type*} [AddCommMonoid β] (l : List α) (f g : α → β)
    (h : ∀ x ∈ l, f x = g x) : (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h1 : f a = g a := h a (by simp)
    have h2 : (l.map f).sum = (l.map g).sum :=
      ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, h1, h2]

/-- Leibniz splitting of a jet-word product under one more derivative:
differentiating `Π J` in direction `s₀` distributes over the factors,
extending one word each. -/
def expJetSplit {d : ℕ} (s₀ : ComplexDerivativeSlot d) :
    List (List (ComplexDerivativeSlot d)) → List (List (List (ComplexDerivativeSlot d)))
  | [] => []
  | u :: us => ((s₀ :: u) :: us) :: ((expJetSplit s₀ us).map fun rest => u :: rest)

/-- Explicit Faà normal form for exp-jets: `cIJ w (exp∘h)` equals the
evaluation below times `exp∘h`, with h-independent coefficients/words. -/
def expJetForm {d : ℕ} : List (ComplexDerivativeSlot d) →
    List (ℂ × List (List (ComplexDerivativeSlot d)))
  | [] => [(1, [])]
  | s₀ :: ss => (expJetForm ss).flatMap fun (c, us) =>
      ((expJetSplit s₀ us).map fun vs => (c, vs)) ++ [(c, us ++ [[s₀]])]

/-- Evaluation of the Faà normal form against jet values. -/
def expJetEval {d : ℕ} (terms : List (ℂ × List (List (ComplexDerivativeSlot d))))
    (h : ComplexSpace d → ℂ) (x : ComplexSpace d) : ℂ :=
  ((terms.map fun (c, us) => c * ((us.map fun u => complexIndependentJet u h x).prod)).sum)

/-- The summand of the Faà expansion as an indexed family (one function per
coefficient/word-list pair). -/
def expJetSummand {d : ℕ} (h : ComplexSpace d → ℂ)
    (p : ℂ × List (List (ComplexDerivativeSlot d))) : ComplexSpace d → ℂ :=
  fun y => match p with
    | (c, us) => c * (((us.map fun u => complexIndependentJet u h y).prod) * Complex.exp (h y))

/-- Evaluation distributes over the outer exponential factor. -/
theorem expJetEval_mul_exp {d : ℕ} (terms : List (ℂ × List (List (ComplexDerivativeSlot d))))
    (h : ComplexSpace d → ℂ) (y : ComplexSpace d) :
    expJetEval terms h y * Complex.exp (h y) =
      ((terms.map fun (c, us) => c * (((us.map fun u => complexIndependentJet u h y).prod) * Complex.exp (h y))).sum) := by
  unfold expJetEval
  rw [list_sum_map_mul_right]
  apply list_sum_congr
  intro p _
  obtain ⟨c, us⟩ := p
  ring

/-- Flat-map sums split over the outer list. -/
theorem list_sum_flatMap {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).sum = ((l.map fun a => (f a).sum).sum) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Evaluation distributes over flatMap. -/
theorem expJetEval_flatMap {d : ℕ} (l : List (ℂ × List (List (ComplexDerivativeSlot d))))
    (f : ℂ × List (List (ComplexDerivativeSlot d)) → List (ℂ × List (List (ComplexDerivativeSlot d))))
    (h : ComplexSpace d → ℂ) (x : ComplexSpace d) :
    expJetEval (l.flatMap f) h x = ((l.map fun a => expJetEval (f a) h x).sum) := by
  unfold expJetEval
  rw [List.map_flatMap, list_sum_flatMap]
/-- A finite product of jet-values is differentiable (single-map form). -/
theorem differentiableAt_list_prod_single {d : ℕ}
    (us : List (List (ComplexDerivativeSlot d))) (h : ComplexSpace d → ℂ)
    (x : ComplexSpace d)
    (hh : ∀ u ∈ us, DifferentiableAt ℝ (complexIndependentJet u h) x) :
    DifferentiableAt ℝ (fun y => ((us.map fun u => complexIndependentJet u h y).prod)) x := by
  induction us with
  | nil => simp
  | cons u us ih =>
    have h1 : DifferentiableAt ℝ (complexIndependentJet u h) x :=
      hh u (by simp)
    have h2 : DifferentiableAt ℝ (fun y => ((us.map fun u => complexIndependentJet u h y).prod)) x :=
      ih (fun v hv => hh v (by simp [hv]))
    have heq : (fun y => (((u :: us).map fun u => complexIndependentJet u h y).prod))
        = (fun y => complexIndependentJet u h y * ((us.map fun u => complexIndependentJet u h y).prod)) := by
      funext y
      simp only [List.map_cons, List.prod_cons]
    rw [heq]
    exact h1.mul h2

/-- Jets respect eventual equality (locality): agreement near `x` gives
equal jets at `x`. Needed to transport jet identities through EqOn. -/
theorem complexIndependentJet_eventuallyEq {d : ℕ} (w : List (ComplexDerivativeSlot d))
    (f g : ComplexSpace d → ℂ) (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hf : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u f) y)
    (h : ∀ y ∈ D, f y = g y) :
    ∀ x ∈ D, complexIndependentJet w f x = complexIndependentJet w g x := by
  induction w with
  | nil => intro x hx; exact h x hx
  | cons slot rest ih =>
    intro x hx
    have h1 : HasFDerivAt (complexIndependentJet rest f)
        (fderiv ℝ (complexIndependentJet rest f) x) x :=
      (hf rest x hx).hasFDerivAt
    have heq : (complexIndependentJet rest f) =ᶠ[𝓝 x] (complexIndependentJet rest g) := by
      filter_upwards [hD.mem_nhds hx] with y hy
      exact ih y hy
    have h2 := h1.congr_of_eventuallyEq heq.symm
    have h3 : fderiv ℝ (complexIndependentJet rest g) x
        = fderiv ℝ (complexIndependentJet rest f) x := h2.fderiv
    show fderiv ℝ _ x (Pi.single slot.1 (if slot.2 then Complex.I else 1)) =
      fderiv ℝ _ x (Pi.single slot.1 (if slot.2 then Complex.I else 1))
    rw [h3]

/-- fderiv of a jet-word product times an exponential: Leibniz over the
factors plus the outer-exp chain factor (which appends `[s₀]`). -/
theorem fderiv_prod_jetSplit {d : ℕ} (s₀ : ComplexDerivativeSlot d)
    (us : List (List (ComplexDerivativeSlot d))) (h : ComplexSpace d → ℂ)
    (D : Set (ComplexSpace d)) (_hD : IsOpen D)
    (hh : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u h) y) :
    ∀ x ∈ D, fderiv ℝ (fun y => ((us.map fun u => complexIndependentJet u h y).prod) *
      Complex.exp (h y)) x (Pi.single s₀.1 (if s₀.2 then Complex.I else 1)) =
      (((expJetSplit s₀ us).map fun vs => ((vs.map fun u => complexIndependentJet u h x).prod)).sum
        + ((us.map fun u => complexIndependentJet u h x).prod) * complexIndependentJet [s₀] h x) *
      Complex.exp (h x) := by
  intro x hx
  induction us with
  | nil =>
    simp only [List.map_nil, List.prod_nil, expJetSplit, List.map_nil, List.sum_nil,
      zero_add, one_mul]
    have hexp : HasFDerivAt (fun y => Complex.exp (h y))
        ((Complex.exp (h x)) • fderiv ℝ h x) x :=
      ((hh [] x hx).hasFDerivAt).cexp
    have hJ : fderiv ℝ h x (Pi.single s₀.1 (if s₀.2 then Complex.I else 1)) =
        complexIndependentJet [s₀] h x := rfl
    rw [hexp.fderiv, smul_apply, smul_eq_mul, hJ, mul_comm]
  | cons u us ih =>
    have hJu : DifferentiableAt ℝ (fun y => complexIndependentJet u h y) x := hh u x hx
    have hrest : DifferentiableAt ℝ
        (fun y => ((us.map fun u => complexIndependentJet u h y).prod) *
          Complex.exp (h y)) x :=
      ((differentiableAt_list_prod_single us h x (fun u _ => hh u x hx)).mul
        (((hh [] x hx).hasFDerivAt.cexp).differentiableAt))
    have hassoc : (fun y => (((u :: us).map fun u => complexIndependentJet u h y).prod) *
        Complex.exp (h y)) =
        ((fun y => complexIndependentJet u h y) * fun y => (((us.map fun u => complexIndependentJet u h y).prod) * Complex.exp (h y))) := by
      funext y
      simp only [List.map_cons, List.prod_cons, Pi.mul_apply, mul_assoc]
    have hmul := fderiv_mul hJu hrest
    have hcons : fderiv ℝ (fun y => complexIndependentJet u h y) x
        (Pi.single s₀.1 (if s₀.2 then Complex.I else 1)) =
        complexIndependentJet (s₀ :: u) h x := rfl
    rw [hassoc, hmul]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [hcons, ih]
    simp only [expJetSplit, List.map_cons, List.map_map, List.prod_cons, List.sum_cons,
      list_sum_map_mul_left, Function.comp_def, mul_assoc]
    ring

/-- Faà closed form: exp-jets expand into the explicit normal form applied
to inner jets, times the exponential. -/
theorem expJetForm_correct {d : ℕ} (w : List (ComplexDerivativeSlot d))
    (h : ComplexSpace d → ℂ) (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hh : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u h) y) :
    ∀ x ∈ D, complexIndependentJet w (fun y => Complex.exp (h y)) x =
      expJetEval (expJetForm w) h x * Complex.exp (h x) := by
  intro x hx
  induction w generalizing x with
  | nil =>
    simp only [complexIndependentJet, expJetForm, expJetEval, List.map_cons,
      List.map_nil, List.prod_nil, mul_one, one_mul, List.sum_cons, List.sum_nil,
      add_zero]
  | cons s₀ ss ih =>
    have hss : ∀ y ∈ D, complexIndependentJet ss (fun y => Complex.exp (h y)) y =
        expJetEval (expJetForm ss) h y * Complex.exp (h y) :=
      fun y hy => ih y hy
    have heq : (fun y => expJetEval (expJetForm ss) h y * Complex.exp (h y)) =ᶠ[𝓝 x]
        complexIndependentJet ss (fun y => Complex.exp (h y)) := by
      filter_upwards [hD.mem_nhds hx] with y hy
      exact (hss y hy).symm
    have hdiffF : ∀ a ∈ expJetForm ss, DifferentiableAt ℝ (expJetSummand h a) x := by
      intro a ha
      obtain ⟨c, us⟩ := a
      show DifferentiableAt ℝ
        (fun y => c * (((us.map fun u => complexIndependentJet u h y).prod) * Complex.exp (h y))) x
      apply DifferentiableAt.const_mul
      exact ((differentiableAt_list_prod_single us h x (fun u _ => hh u x hx)).mul
        (((hh [] x hx).hasFDerivAt.cexp).differentiableAt))
    have hG : (fun y => expJetEval (expJetForm ss) h y * Complex.exp (h y)) =
        (fun y => (((expJetForm ss).map fun a => expJetSummand h a y).sum)) := by
      funext y
      rw [expJetEval_mul_exp]
      apply list_sum_congr
      intro p _
      obtain ⟨c, us⟩ := p
      rfl
    have hE : DifferentiableAt ℝ (fun y => expJetEval (expJetForm ss) h y * Complex.exp (h y)) x := by
      rw [hG]
      exact differentiableAt_list_sum_indexed (expJetForm ss) (expJetSummand h) _ hdiffF
    have hLHS : complexIndependentJet (s₀ :: ss) (fun y => Complex.exp (h y)) x =
        fderiv ℝ (fun y => expJetEval (expJetForm ss) h y * Complex.exp (h y)) x
          (Pi.single s₀.1 (if s₀.2 then Complex.I else 1)) := by
      have h1 : complexIndependentJet (s₀ :: ss) (fun y => Complex.exp (h y)) x =
          fderiv ℝ (complexIndependentJet ss (fun y => Complex.exp (h y))) x
            (Pi.single s₀.1 (if s₀.2 then Complex.I else 1)) := rfl
      rw [h1, ((hE.hasFDerivAt).congr_of_eventuallyEq heq.symm).fderiv]
    have hterm : ∀ (c : ℂ) (us : List (List (ComplexDerivativeSlot d))),
        fderiv ℝ (fun y => expJetSummand h (c, us) y) x (Pi.single s₀.1 (if s₀.2 then Complex.I else 1)) =
        ((c * (((expJetSplit s₀ us).map fun vs => ((vs.map fun u => complexIndependentJet u h x).prod)).sum))
          + c * (((us.map fun u => complexIndependentJet u h x).prod) * complexIndependentJet [s₀] h x)) * Complex.exp (h x) := by
      intro c us
      have hP : DifferentiableAt ℝ (fun y => ((us.map fun u => complexIndependentJet u h y).prod) * Complex.exp (h y)) x :=
        ((differentiableAt_list_prod_single us h x (fun u _ => hh u x hx)).mul
          (((hh [] x hx).hasFDerivAt.cexp).differentiableAt))
      show fderiv ℝ (fun y => c * (((us.map fun u => complexIndependentJet u h y).prod) * Complex.exp (h y)))
        x (Pi.single s₀.1 (if s₀.2 then Complex.I else 1)) = _
      rw [fderiv_const_mul hP, smul_apply, fderiv_prod_jetSplit s₀ us h D hD hh x hx,
        smul_eq_mul, ← mul_assoc, mul_add]
    have hRHS : expJetEval (expJetForm (s₀ :: ss)) h x * Complex.exp (h x) =
        ((((expJetForm ss).map fun (c, us) => (((expJetSplit s₀ us).map fun vs => c * ((vs.map fun u => complexIndependentJet u h x).prod)).sum) + c * (((us.map fun u => complexIndependentJet u h x).prod) * complexIndependentJet [s₀] h x))).sum) * Complex.exp (h x) := by
      rw [show expJetForm (s₀ :: ss) = (expJetForm ss).flatMap (fun (c, us) => ((expJetSplit s₀ us).map fun vs => (c, vs)) ++ [(c, us ++ [[s₀]])]) from rfl, expJetEval_flatMap]
      congr 1
      apply list_sum_congr
      intro p hp
      obtain ⟨c, us⟩ := p
      simp only [expJetEval, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.prod_append, List.prod_cons, List.prod_nil, mul_one, Function.comp_def, List.map_map]
    have hdist : fderiv ℝ (fun y => (((expJetForm ss).map fun a => expJetSummand h a y).sum)) x
        (Pi.single s₀.1 (if s₀.2 then Complex.I else 1)) =
        (((expJetForm ss).map fun a => fderiv ℝ (fun y => expJetSummand h a y) x
          (Pi.single s₀.1 (if s₀.2 then Complex.I else 1))).sum) :=
      fderiv_list_sum_indexed (expJetForm ss) (expJetSummand h) _ _ (fun a ha => hdiffF a ha)
    rw [hLHS, hG, hdist, hRHS, list_sum_map_mul_right]
    apply list_sum_congr
    intro p hp
    obtain ⟨c, us⟩ := p
    show fderiv ℝ (fun y => expJetSummand h (c, us) y) x (Pi.single s₀.1 (if s₀.2 then Complex.I else 1)) =
      ((((expJetSplit s₀ us).map fun vs => c * ((vs.map fun u => complexIndependentJet u h x).prod)).sum) +
        c * (((us.map fun u => complexIndependentJet u h x).prod) * complexIndependentJet [s₀] h x)) * Complex.exp (h x)
    rw [hterm c us, list_sum_map_mul_left]

/-- Evaluation of a finite formula sum is the sum of evaluations. -/
theorem packetFormula_eval_sum (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (fs : List (PacketFormula C)) (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x = (fs.map fun f => f.eval v x).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    show f.eval v x + (PacketFormula.sum fs).eval v x
      = ((f :: fs).map fun g => g.eval v x).sum
    rw [ih, List.map_cons, List.sum_cons]

/-- The transition formula evaluates to parent minus the truncated
children with exponential weights (list-sum form). -/
theorem transition_eval_eq (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (sign : Bool) (j : Fin m) (α : Space j.val) (l : List ℝ)
    (x : ComplexSpace (n + k)) :
    (PacketFormula.transition sign j α l).eval v x =
      v (.raw sign ⟨j.castSucc, α⟩) x -
        ((l.map fun (a : ℝ) => Complex.exp (-(a : ℂ) * Complex.exp (v (.logarithm sign j j) x)) *
          v (.raw sign (PacketLabel.child j α a)) x).sum) := by
  simp only [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
    PacketFormula.eval, packetFormula_eval_sum, List.map_map, Function.comp_def,
    neg_one_mul, sub_eq_add_neg]

/-- Jets of a parent-minus-finset-sum remainder split into the parent jet
minus the summed jets (finsum-based; needs no separate neg/list rules). -/
theorem remainder_jet_expand {d : ℕ} (P : ComplexSpace d → ℂ) (S : Finset ℝ)
    (F : ℝ → ComplexSpace d → ℂ) (w : List (ComplexDerivativeSlot d))
    (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hP : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u P) y)
    (hF : ∀ a ∈ S, ∀ u y, y ∈ D →
      DifferentiableAt ℝ (complexIndependentJet u (F a)) y) :
    ∀ x ∈ D, complexIndependentJet w (fun x => P x - ∑ a ∈ S, F a x) x
      = complexIndependentJet w P x - ∑ a ∈ S, complexIndependentJet w (F a) x := by
  induction w with
  | nil => intro x _; rfl
  | cons slot rest ih =>
    intro x hx
    have hnear : complexIndependentJet rest (fun x => P x - ∑ a ∈ S, F a x)
        =ᶠ[𝓝 x] fun y =>
          complexIndependentJet rest P y - ∑ a ∈ S, complexIndependentJet rest (F a) y := by
      filter_upwards [hD.mem_nhds hx] with y hy
      exact ih y hy
    have hPd : DifferentiableAt ℝ (complexIndependentJet rest P) x :=
      hP rest x hx
    have hSd' : DifferentiableAt ℝ
        (fun y => ∑ a ∈ S, complexIndependentJet rest (F a) y) x :=
      DifferentiableAt.fun_sum (fun a ha => hF a ha rest x hx)
    have hFdiff : ∀ a ∈ S, DifferentiableAt ℝ (complexIndependentJet rest (F a)) x :=
      fun a ha => hF a ha rest x hx
    rw [show complexIndependentJet (slot :: rest) (fun x => P x - ∑ a ∈ S, F a x) x
        = fderiv ℝ (complexIndependentJet rest (fun x => P x - ∑ a ∈ S, F a x)) x
          (Pi.single slot.1 (if slot.2 then Complex.I else 1)) from rfl,
      hnear.fderiv_eq,
      show (fun y => complexIndependentJet rest P y - ∑ a ∈ S, complexIndependentJet rest (F a) y)
        = ((complexIndependentJet rest P) - (fun y => ∑ a ∈ S, complexIndependentJet rest (F a) y))
        from rfl,
      fderiv_sub hPd hSd', sub_apply, fderiv_fun_sum hFdiff]
    congr 1
    exact sum_apply _ _ _

/-- Jets factor through a constant multiplier. -/
theorem complexIndependentJet_const_mul {d : ℕ} (w : List (ComplexDerivativeSlot d))
    (c : ℂ) (f : ComplexSpace d → ℂ) (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hcf : ∀ u y, y ∈ D → DifferentiableAt ℝ
      (complexIndependentJet u (fun y => c * f y)) y)
    (hf : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u f) y) :
    ∀ x ∈ D, complexIndependentJet w (fun y => c * f y) x
      = c * complexIndependentJet w f x := by
  induction w with
  | nil => intro x _; rfl
  | cons s₀ ss ih =>
    intro x hx
    have heq : complexIndependentJet ss (fun y => c * f y)
        =ᶠ[𝓝 x] fun y => c * complexIndependentJet ss f y := by
      filter_upwards [hD.mem_nhds hx] with y hy using ih y hy
    have key : fderiv ℝ (complexIndependentJet ss (fun y => c * f y)) x
        = fderiv ℝ (fun y => c * complexIndependentJet ss f y) x :=
      ((((hcf ss x hx).hasFDerivAt).congr_of_eventuallyEq heq.symm).fderiv).symm
    show fderiv ℝ (complexIndependentJet ss (fun y => c * f y)) x
        (Pi.single s₀.1 (if s₀.2 then Complex.I else 1))
      = c * complexIndependentJet (s₀ :: ss) f x
    rw [key, fderiv_const_mul (hf ss x hx), smul_apply, smul_eq_mul]
    simp only [complexIndependentJet]

/-- Leibniz-split word lists lie below the lengthened word. -/
theorem expJetSplit_mem_sublist {d : ℕ} (s₀ : ComplexDerivativeSlot d)
    (ss : List (ComplexDerivativeSlot d)) :
    ∀ (us : List (List (ComplexDerivativeSlot d)))
      (vs : List (List (ComplexDerivativeSlot d))),
      vs ∈ expJetSplit s₀ us → (∀ u₀ ∈ us, u₀.Sublist ss) →
      ∀ u ∈ vs, u.Sublist (s₀ :: ss) := by
  intro us
  induction us with
  | nil =>
    intro vs hvs hus u hu
    simp only [expJetSplit, List.mem_nil_iff] at hvs
  | cons u₀ us ih =>
    intro vs hvs hus u hu
    simp only [expJetSplit, List.mem_cons, List.mem_map] at hvs
    obtain (rfl | ⟨rest, hrest, rfl⟩) := hvs
    · simp only [List.mem_cons] at hu
      obtain (rfl | hmem) := hu
      · exact (hus u₀ List.mem_cons_self).cons_cons s₀
      · exact (hus u (List.mem_cons_of_mem _ hmem)).cons _
    · simp only [List.mem_cons] at hu
      obtain (huEq | hmem) := hu
      · rw [huEq]
        exact (hus u₀ List.mem_cons_self).cons _
      · exact ih rest hrest (fun u' h' => hus u' (List.mem_cons_of_mem _ h'))
          u hmem

/-- Faà normal-form words are sublists of the queried word. -/
theorem expJetForm_mem_sublist {d : ℕ} :
    ∀ (w : List (ComplexDerivativeSlot d))
      (p : ℂ × List (List (ComplexDerivativeSlot d))), p ∈ expJetForm w →
      ∀ u ∈ p.2, u.Sublist w := by
  intro w
  induction w with
  | nil =>
    intro p hp u hu
    simp only [expJetForm, List.mem_singleton] at hp
    subst hp
    simp at hu
  | cons s₀ ss ih =>
    intro p hp u hu
    simp only [expJetForm, List.mem_flatMap] at hp
    obtain ⟨q, hq, hpq⟩ := hp
    obtain ⟨c, us⟩ := q
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hpq
    obtain (⟨vs, hvs, hvsP⟩ | hsing) := hpq
    · subst hvsP
      simp only at hu
      exact expJetSplit_mem_sublist s₀ ss us vs hvs
        (fun u' hu' => ih (c, us) hq u' hu') u hu
    · subst hsing
      simp only [List.mem_append, List.mem_singleton] at hu
      obtain (hmem | hlast) := hu
      · exact (ih (c, us) hq u hmem).cons _
      · subst hlast
        exact (List.nil_sublist ss).cons_cons s₀

end Hilbert16.PacketCalculus
