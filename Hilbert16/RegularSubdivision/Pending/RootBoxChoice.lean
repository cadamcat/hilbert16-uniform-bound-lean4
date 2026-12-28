import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.Covers.Certified
import Hilbert16.Blueprint.Subdivision.Covers.Regular
import Hilbert16.Blueprint.Subdivision.Covers.RootStateRoom
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.DefinablePolynomialFamilies
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Pending.RootBoxField
import Hilbert16.RegularSubdivision.Pending.RootBoxGood
import Hilbert16.RegularSubdivision.Pending.RootBoxSet
import Hilbert16.RegularSubdivision.Pending.RootBoxWitness
import Hilbert16.RegularSubdivision.RegularRoomSubdivision
import Hilbert16.TerminalModels.BoxDataChoice
import Hilbert16.TerminalModels.Pending.DefinableChoice
/-! # Definable parameter-only data of a terminal box with a state room

A terminal box whose simple-root branch keeps its state room has a
representation, on the same piece and at the same tolerance, with globally
subanalytic ordinary inputs, profile coefficients and zero-profile root.

Proof.
1. Nozero branch: `Hilbert16.TerminalModels.exists_definable_nozero_box`
   gives definable ordinary inputs and coefficients with a lower bound; that is
   `TerminalBoxForm.Regular`'s first branch.
2. Simple-root branch. The factor field is cut off outside its doubled ball
   and continued there affinely in the state, so that it has a simple zero of
   slope one at a far state for every ordinary input and profile
   (`cutField`, `cutField_far_root`). The candidate data `(p, o, b, y₀)`
   satisfying `RootBoxData` (scalar identity with some positive amplitude, a
   simple root with state room for the profile of each point of the fibre, and
   a zero-profile state which is such a root or the far state) form a
   definable set (`rootBoxSet_definable`), and the original data witness every
   fibre (`rootBoxData_of_form`). A definable choice gives definable
   `(o, b, y₀)`. The new root at a profile `Y` is `y₀` for `Y = 0`, a good
   root for `Y` if one exists, and the far state otherwise.
Source: 09-subdivision.tex:50–67,370–401.
-/

noncomputable section

namespace Hilbert16.RegularSubdivision

open Set Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Definable data satisfying `RootBoxData` over every parameter give a regular
terminal box on the same piece and at the same tolerance. -/
theorem regular_root_box_of_data {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    {c : ℝ} (hc : 0 < c)
    (o : Space a → Space N.factor.ordinaryCount) (b : Space a → Space N.profiles.count)
    (y₀ : Space a → ℝ)
    (ho : ∀ i, GloballySubanalyticOn univ (fun p => o p i))
    (hb : ∀ j, GloballySubanalyticOn univ (fun p => b p j))
    (hy₀ : GloballySubanalyticOn univ y₀)
    (hdata : ∀ p, RootBoxData P N.factor.field N.factor.center N.factor.radius ε c
      N.profiles.clockPower N.clockPower p (o p) (b p) (y₀ p)) :
    ∃ N' : TerminalBoxForm P ε, N'.Regular := by
  classical
  choose α hα hbox using fun p => (hdata p).1
  have hR : 0 < N.factor.radius := N.factor.radius_positive
  have hroom := N.factor.larger_room
  have hsub : Metric.ball N.factor.center N.factor.radius ⊆
      Metric.ball N.factor.center (2 * N.factor.radius) :=
    Metric.ball_subset_ball (by linarith)
  let cut := cutField N.factor.field N.factor.center N.factor.radius
    (farState N.factor.center N.factor.radius) hroom
  let root' : Space a → Space N.profiles.count → ℝ := fun p Y =>
    if Y = 0 then y₀ p else
      if h : ∃ y, RootGood P N.factor.field N.factor.center N.factor.radius ε c
          N.profiles.clockPower p (o p) (b p) Y y then h.choose
      else farState N.factor.center N.factor.radius
  let profiles' : ScalarProfiles a :=
    { count := N.profiles.count
      coefficient := fun j p => b p j
      clockPower := N.profiles.clockPower
      statePower := N.profiles.statePower
      nonconstant := N.profiles.nonconstant }
  let factor' : ScalarFactor a profiles'.count :=
    { ordinaryCount := N.factor.ordinaryCount
      ordinary := o
      center := N.factor.center
      radius := N.factor.radius
      radius_positive := hR
      field := cut
      larger_room := fun _ h => h }
  have hX (x : Space (a + 2)) : profiles'.value (fun j => x (Fin.castAdd 2 j))
      (P.coordinate x).1 1 =
        rootProfileAt P N.profiles.clockPower (b (fun i => x (Fin.castAdd 2 i))) x := by
    funext j
    simp only [profiles', ScalarProfiles.value, rootProfileAt, Real.rpow_eq_pow, Real.one_rpow,
      mul_one]
  -- Every new root is a simple zero of the cut-off field with margin `min c 1`.
  have hany (p : Space a) (Y : Space N.profiles.count) :
      cut.realValue (rootArgs (o p) Y (root' p Y)) = 0 ∧
        min c 1 ≤ |deriv (fun z => cut.realValue (rootArgs (o p) Y z)) (root' p Y)| := by
    have hfar := cutField_far_root N.factor.field N.factor.center N.factor.radius hroom (o p) Y
    by_cases hY : Y = 0
    · have hr : root' p Y = y₀ p := if_pos hY
      rw [hr]
      rcases (hdata p).2.2 with h | ⟨h, -⟩
      · rw [hY]
        obtain ⟨h1, h2, -⟩ := rootGood_cut hR hroom (farState N.factor.center N.factor.radius) h
        exact ⟨h1, (min_le_left _ _).trans h2⟩
      · rw [h]
        refine ⟨hfar.1, ?_⟩
        rw [hfar.2, abs_one]
        exact min_le_right _ _
    · by_cases hex : ∃ y, RootGood P N.factor.field N.factor.center N.factor.radius ε c
          N.profiles.clockPower p (o p) (b p) Y y
      · have hr : root' p Y = hex.choose := by
          simp only [root', if_neg hY, dif_pos hex]
        rw [hr]
        obtain ⟨h1, h2, -⟩ := rootGood_cut hR hroom (farState N.factor.center N.factor.radius)
          hex.choose_spec
        exact ⟨h1, (min_le_left _ _).trans h2⟩
      · have hr : root' p Y = farState N.factor.center N.factor.radius := by
          simp only [root', if_neg hY, dif_neg hex]
        rw [hr]
        refine ⟨hfar.1, ?_⟩
        rw [hfar.2, abs_one]
        exact min_le_right _ _
  -- At the profile of a point, the new root is a good root.
  have hgood (x : Space (a + 2)) (hx : x ∈ P.region) :
      RootGood P N.factor.field N.factor.center N.factor.radius ε c N.profiles.clockPower
        (fun i => x (Fin.castAdd 2 i)) (o (fun i => x (Fin.castAdd 2 i)))
        (b (fun i => x (Fin.castAdd 2 i)))
        (rootProfileAt P N.profiles.clockPower (b (fun i => x (Fin.castAdd 2 i))) x)
        (root' (fun i => x (Fin.castAdd 2 i))
          (rootProfileAt P N.profiles.clockPower (b (fun i => x (Fin.castAdd 2 i))) x)) := by
    by_cases hY : rootProfileAt P N.profiles.clockPower (b (fun i => x (Fin.castAdd 2 i))) x = 0
    · have hr : root' (fun i => x (Fin.castAdd 2 i))
          (rootProfileAt P N.profiles.clockPower (b (fun i => x (Fin.castAdd 2 i))) x) =
          y₀ (fun i => x (Fin.castAdd 2 i)) := if_pos hY
      rw [hr]
      rcases (hdata (fun i => x (Fin.castAdd 2 i))).2.2 with h | ⟨-, h⟩
      · rw [hY]
        exact h
      · exact absurd hY (h x hx rfl)
    · have hex := (hdata (fun i => x (Fin.castAdd 2 i))).2.1 x hx rfl
      have hr : root' (fun i => x (Fin.castAdd 2 i))
          (rootProfileAt P N.profiles.clockPower (b (fun i => x (Fin.castAdd 2 i))) x) =
          hex.choose := by
        simp only [root', if_neg hY, dif_pos hex]
      rw [hr]
      exact hex.choose_spec
  have hpt (x : Space (a + 2)) (hx : x ∈ P.region) :=
    rootGood_cut hR hroom (farState N.factor.center N.factor.radius) (hgood x hx)
  have hmem (x : Space (a + 2)) (hx : x ∈ P.region) :
      complexify (rootArgs (o (fun i => x (Fin.castAdd 2 i)))
        (rootProfileAt P N.profiles.clockPower (b (fun i => x (Fin.castAdd 2 i))) x)
        (P.coordinate x).2) ∈ Metric.ball N.factor.center N.factor.radius :=
    (hbox _ x hx rfl).2.1
  let N' : TerminalBoxForm P ε :=
    { profiles := profiles'
      pure_time := N.pure_time
      factor := factor'
      amplitude := α
      amplitude_positive := fun _ _ => hα _
      clockPower := N.clockPower
      profile_small := fun x hx j => by
        rw [hX]
        exact (hbox _ x hx rfl).1 j
      room := fun x hx => by
        rw [hX]
        exact hmem x hx
      identity := fun x hx => by
        show P.scalar _ _ = _ * _ * cut.realValue (rootArgs _ _ _)
        rw [hX, cutField_realValue_of_mem _ _ _ _ hroom (hsub (hmem x hx))]
        exact (hbox _ x hx rfl).2.2.1
      alternative := Or.inr ⟨root', min c 1, lt_min hc one_pos, fun x hx => by
          dsimp only
          rw [hX]
          obtain ⟨h1, h2, h3⟩ := hpt x hx
          exact ⟨h1, (min_le_left _ _).trans h2, (h3 x hx rfl rfl).1, (hany _ 0).1,
            (hany _ 0).2⟩,
        ⟨1, one_pos, fun x _ => by
          dsimp only
          intro Y _
          exact hany _ Y⟩⟩ }
  refine ⟨N', ho, hb, Or.inr ⟨root', min c 1, lt_min hc one_pos, fun x hx => ?_, ?_, ?_, ?_⟩⟩
  · show _ ∧ _
    rw [hX]
    obtain ⟨h1, h2, h3⟩ := hpt x hx
    exact ⟨h1, (min_le_left _ _).trans h2, (h3 x hx rfl rfl).1, (hany _ 0).1, (hany _ 0).2⟩
  · refine ⟨1, one_pos, fun x _ => ?_⟩
    dsimp only
    intro Y _
    exact hany _ Y
  · intro x hx
    dsimp only
    intro w hw
    have hw' : w ∈ uIcc (root' (fun i => x (Fin.castAdd 2 i))
        (rootProfileAt P N.profiles.clockPower (b (fun i => x (Fin.castAdd 2 i))) x))
        (P.coordinate x).2 := by
      rw [← hX]
      exact hw
    obtain ⟨-, -, h3⟩ := hpt x hx
    obtain ⟨h4, h5⟩ := (h3 x hx rfl rfl).2 w hw'
    have hXN : N'.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1 =
        rootProfileAt P N.profiles.clockPower (b (fun i => x (Fin.castAdd 2 i))) x := hX x
    rw [hXN]
    exact ⟨h4, (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)).trans h5⟩
  · exact hy₀.congr fun p _ => (if_pos rfl).symm

/-- A terminal box with a state room for its simple root has a regular
representation on the same piece and at the same tolerance.
Source: 09-subdivision.tex:50–67,370–401. -/
theorem exists_regular_box_of_stateRegular {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (hN : BoxStateRegular N) :
    ∃ N' : TerminalBoxForm P ε, N'.Regular := by
  classical
  rcases hN with ⟨c, hc, hbound⟩ | ⟨root, c, hc, hroot, -, hstate⟩
  · obtain ⟨N', c', hc', hb', ho, hco⟩ :=
      Hilbert16.TerminalModels.exists_definable_nozero_box N hc hbound
    exact ⟨N', ho, hco, Or.inl ⟨c', hc', hb'⟩⟩
  · have hT := rootBoxSet_definable P N.factor.ordinaryCount N.profiles.count N.factor.field
      N.factor.center N.factor.radius_positive N.factor.larger_room ε c N.profiles.clockPower
      N.clockPower
    obtain ⟨σ, hσdef, hσ⟩ := Hilbert16.TerminalModels.exists_definable_choice hT
    have hdata (p : Space a) : RootBoxData P N.factor.field N.factor.center N.factor.radius ε c
        N.profiles.clockPower N.clockPower p
        (fun i => σ p (Fin.castAdd 1 (Fin.castAdd N.profiles.count i)))
        (fun j => σ p (Fin.castAdd 1 (Fin.natAdd N.factor.ordinaryCount j)))
        (σ p (Fin.natAdd (N.factor.ordinaryCount + N.profiles.count) 0)) := by
      obtain ⟨y, hy⟩ := rootBoxData_of_form N root hroot hstate p
      have h := hσ p (rootData (N.factor.ordinary p) (fun j => N.profiles.coefficient j p) y) (by
        simp only [rootBoxSet, mem_ofPred_eq, vP_append, vO_append, vB_append, vY0_append,
          rootData_o, rootData_b, rootData_y]
        exact hy)
      simp only [rootBoxSet, mem_ofPred_eq, vP_append, vO_append, vB_append, vY0_append] at h
      exact h
    exact regular_root_box_of_data N hc _ _ _ (fun i => hσdef _) (fun j => hσdef _) (hσdef _) hdata

end Hilbert16.RegularSubdivision
