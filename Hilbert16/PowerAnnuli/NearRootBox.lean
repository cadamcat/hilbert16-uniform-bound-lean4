import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceCatalog
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame2
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormExists
import Hilbert16.BoxKernels.SimpleZero.MixExplicit
import Hilbert16.BoxKernels.SimpleZero.Skeleton
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.EngineCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.PowerAnnuli.NearRootBase
import Hilbert16.PowerAnnuli.NearRootData
import Hilbert16.PowerAnnuli.OrdinaryBall
import Hilbert16.PowerAnnuli.Pending.ComparableNegativeLength
import Hilbert16.PowerAnnuli.Pending.DataSwapBall
import Hilbert16.PowerAnnuli.Pending.FormDataBallRoom
import Hilbert16.PowerAnnuli.Pending.NearRootIdentity
import Hilbert16.PowerAnnuli.Pending.NearRootLargerRoom
import Hilbert16.PowerAnnuli.Pending.NearRootProfileBound
import Hilbert16.PowerAnnuli.Pending.NearRootRoom
import Hilbert16.PowerAnnuli.Pending.NearRootSimple
import Hilbert16.PowerAnnuli.Pending.NearRootStateBound
import Hilbert16.PowerAnnuli.PieceCut
import Hilbert16.PowerAnnuli.SwapBase
import Hilbert16.PowerAnnuli.SwapComparable
import Hilbert16.PowerAnnuli.SwapNearRoot
import Hilbert16.PowerAnnuli.UnitDefinable
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.StateScaling
import Hilbert16.TerminalAnnuli.AnnulusData
/-!
# The near-root band of the power-swap annulus is a simple-root box

For `k > 0`, near `z = U/(kT) = 1` the power-swap annulus is, in the
coordinates `(T, z)`, a simple-root box with zero time exponent, amplitude
one and the factor `F(O, Y ⊙ z^β) - z`, fitting a frame fixed by the annulus
frame. Its terminal catalog consists of the damped mixed letters of its root
branches. The box needs one complex factor ball containing every realized
argument; this is the ordinary-ball room of the annulus factor.
Source: 10-terminal.tex:196-264, 404-416.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint
open Hilbert16.TerminalAnnuli hiding LiteralChartPresentation
open Hilbert16.BoxKernels (argOrdC argProfC)
open Hilbert16.ScalarSubdivision

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

/-- A simple-root box with zero time exponent below the frame tolerance has a
terminal catalog: its root branches in linearized clock form carry the damped
mixed letters. Source: 10-terminal.tex:220-264. -/
theorem simple_zero_box_catalog (F : TerminalAnalyticFrame) :
    ∃ η : ℝ, 0 < η ∧ ∀ (d a : ℕ) (A : PolynomialFieldFamily d a)
      (P : ScalarIdentityPiece A) (ε : ℝ), 0 < ε → ε ≤ η →
      ∀ N : TerminalBoxForm P ε,
        N.profiles.FitsFrame F → N.factor.FitsFrame F → N.clockPower ∈ F.clockPowers →
        (∃ root : Space a → Space N.profiles.count → ℝ, (∀ x ∈ P.region,
            let p := fun j : Fin a => x (Fin.castAdd 2 j)
            let X := N.profiles.value p (P.coordinate x).1 1
            N.factor.value p X (root p X) = 0 ∧
            F.regularMargin ≤ |deriv (N.factor.value p X) (root p X)| ∧
            |(P.coordinate x).2 - root p X| < ε ∧
            N.factor.value p 0 (root p 0) = 0 ∧
            F.regularMargin ≤ |deriv (N.factor.value p 0) (root p 0)|) ∧
            ScalarRootProfileRoom P N.profiles N.factor root F.regularMargin) →
        N.clockPower = 0 → P.HasLiteralChartAtlas → Nonempty (TerminalPieceCatalog P) := by
  obtain ⟨R, M, hR, hM, hform₀⟩ := Hilbert16.BoxKernels.exists_simple_zero_form F
  obtain ⟨κl, hκl, hlib⟩ := Hilbert16.BoxKernels.damped_low_library
  obtain ⟨δ, hδ, hlow⟩ := Hilbert16.BoxKernels.exists_zero_room_lower F κl hκl hR hM
  obtain ⟨η, hη, hform⟩ := hform₀ (δ / 2) (by positivity)
  refine ⟨η, hη, ?_⟩
  intro d a A P ε hε hle N hprof hfactor hclock hsimple hlam hchart
  obtain ⟨n, Fm, hFm, hcov⟩ := hform d a A P ε hε hle N hprof hfactor hclock hsimple hlam
  obtain ⟨L0⟩ := hchart
  have hlowN : δ ≤ Hilbert16.BoxKernels.dampedLow κl (Hilbert16.BoxKernels.zeroRoomData
      N.factor.ordinaryCount N.profiles.count N.profiles.clockPower (2 * M) R) :=
    hlow _ _ _ (by have := hfactor.1; omega) hprof.1
      (fun j => Finset.mem_image.mpr ⟨_, hprof.2 j, rfl⟩)
  refine Hilbert16.BoxKernels.simple_zero_catalog_of_forms κl hκl hlib Fm hcov (δ := δ)
    (fun i => ?_) (fun i => ?_) L0
  · rw [(hFm i).1, (hFm i).2.1]; exact hlowN
  · linarith [(hFm i).2.2]

/-- The near-root box form. -/
def nearRootBox (N : AnnulusData P ε) (hc : N.clockPower = 1) (hm : N.statePower = 0)
    (hA : AmplitudeDefinable N) {ρ₀ ε' s₀ : ℝ} (hs₀ : 0 < s₀)
    (c : ComplexSpace N.factor.ordinaryCount) (R : ℝ) (hR : 0 < R)
    (hroom : ball (nearRootCenter N s₀ c) (2 * R) ⊆ nearRootDomain N s₀)
    (hprof : ∀ x ∈ (nearRootPiece N ρ₀ hA).region, ∀ j,
      |(nearRootProfiles N).value (fun i => x (Fin.castAdd 2 i))
        ((nearRootPiece N ρ₀ hA).coordinate x).1 1 j| < ε')
    (hreal : ∀ x ∈ (nearRootPiece N ρ₀ hA).region,
      complexify ((nearRootFactor N s₀ c R hR hroom).arguments (fun j => x (Fin.castAdd 2 j))
        ((nearRootProfiles N).value (fun j => x (Fin.castAdd 2 j))
          ((nearRootPiece N ρ₀ hA).coordinate x).1 1)
        ((nearRootPiece N ρ₀ hA).coordinate x).2) ∈
        ball (nearRootFactor N s₀ c R hR hroom).center (nearRootFactor N s₀ c R hR hroom).radius)
    (hsimple : ∃ root : Space a → Space N.profiles.count → ℝ,
      (∀ x ∈ (nearRootPiece N ρ₀ hA).region,
        let p := fun j : Fin a => x (Fin.castAdd 2 j)
        let X := (nearRootProfiles N).value p ((nearRootPiece N ρ₀ hA).coordinate x).1 1
        (nearRootFactor N s₀ c R hR hroom).value p X (root p X) = 0 ∧
        1 / 2 ≤ |deriv ((nearRootFactor N s₀ c R hR hroom).value p X) (root p X)| ∧
        |((nearRootPiece N ρ₀ hA).coordinate x).2 - root p X| < ε' ∧
        (nearRootFactor N s₀ c R hR hroom).value p 0 (root p 0) = 0 ∧
        1 / 2 ≤ |deriv ((nearRootFactor N s₀ c R hR hroom).value p 0) (root p 0)|) ∧
      ScalarRootProfileRoom (nearRootPiece N ρ₀ hA) (nearRootProfiles N)
        (nearRootFactor N s₀ c R hR hroom) root (1 / 2)) :
    TerminalBoxForm (nearRootPiece N ρ₀ hA) ε' where
  profiles := nearRootProfiles N
  pure_time _ := rfl
  factor := nearRootFactor N s₀ c R hR hroom
  amplitude _ := 1
  amplitude_positive _ _ := one_pos
  clockPower := 0
  profile_small := hprof
  room := hreal
  identity := by
    intro x hx
    exact nearRoot_identity N hc hm hs₀.ne' x hx
  alternative := by
    obtain ⟨root, h1, h2⟩ := hsimple
    exact Or.inr ⟨root, 1 / 2, by norm_num, h1, h2⟩

/-- A catalog of a piece whose region is the part of a piece in a set gives
letters for the subarcs staying in that set. -/
theorem coversClass_of_sub_catalog {P Q : ScalarIdentityPiece A} {S : Set (Space (a + 2))}
    (h : Q.region = P.region ∩ S) (hQ : Nonempty (TerminalPieceCatalog Q)) :
    CoversClass P (StaysIn (A := A) S) := by
  obtain ⟨K⟩ := hQ
  refine ⟨List.ofFn K.letter, fun V curve start finish hs hst => ?_⟩
  obtain ⟨j, hj⟩ := K.complete V curve start finish
    ⟨hs.degree, hs.solution, hs.ordered, fun t ht => h ▸ ⟨hs.admissible t ht, hst t ht⟩⟩
  exact ⟨K.letter j, by simp, hj⟩

/-- Near the root with positive amplitude: in the clock `T` and the state
`z = U/(kT)` the equation is the zero-exponent box `z_{log T} = G(Y, z)`,
`G(Y, z) = F(O, Y ⊙ z^β) - z`, with pure-time profiles `Y_j = χ_j k^{β_j}
T^{a_j + β_j}` (profiles with `a_j + β_j = 0` are ordinary arguments), a
simple root `c(Y)` near one with `∂_z G = -1 + O(ε)`, and a fixed frame. The
zero-exponent simple-root branches carry damped mixed letters on the piece
with coordinates `(T, z)`, whose region is the near-root cut. The threshold
`ρ₀` depends only on the frame. The box needs one factor ball containing all
realized arguments: the ordinary-ball room of the annulus factor.
Source: 10-terminal.tex:196-264, 404-416. -/
theorem comparable_near_root_positive_cover (F : TerminalAnalyticFrame) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ ∃ η : ℝ, 0 < η ∧ ∀ {d a : ℕ} {A : PolynomialFieldFamily d a}
      {P : ScalarIdentityPiece A} {ε : ℝ}, 0 < ε → ε ≤ η →
      ∀ N : AnnulusData P ε, N.FitsFrame F → N.clockPower = 1 → N.statePower = 0 →
        LiteralChartPresentation P →
        Preparation.GloballySubanalyticOn P.region (fun x => N.amplitude (fun j => x (Fin.castAdd 2 j))) →
        (∃ ρ r : ℝ, F.room ≤ r ∧ OrdinaryBall N ρ r) →
        CoversClass P (fun V curve start finish =>
          0 < N.amplitude (A.parameter V) ∧
          StaysIn (A := A) {x | |Real.log (swapRatio N x)| < ρ₀} V curve start finish) := by
  obtain ⟨η', hη', hcat⟩ := simple_zero_box_catalog (nearRootFrame F)
  set B := nrExp F with hBd
  have hB0 : 0 ≤ B := nrExp_nonneg F
  set R := nrRoom F with hRd
  have hR : 0 < R := nrRoom_pos F
  have hR8 : R ≤ 1 / 8 := min_le_left _ _
  have hK := F.analyticBound_positive
  have hroomF := F.room_positive
  set ε' := min η' (min (1 / 16) (R / 4)) with hε'd
  have hε'pos : 0 < ε' := lt_min hη' (lt_min (by norm_num) (by positivity))
  have hε'η : ε' ≤ η' := min_le_left _ _
  have hε'16 : ε' ≤ 1 / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hε'R : ε' ≤ R / 4 := (min_le_right _ _).trans (min_le_right _ _)
  set ρ₀ := ε' / 8 with hρ₀d
  have hρ₀ : 0 < ρ₀ := by positivity
  have hρ₀1 : ρ₀ ≤ 1 := by rw [hρ₀d]; linarith
  have hexpB : 1 ≤ Real.exp B := Real.one_le_exp hB0
  have hexp2B : 0 < Real.exp (2 * B) := Real.exp_pos _
  set η := min (ε' * F.room / (64 * (F.analyticBound + 1) * Real.exp (2 * B)))
    (ε' / (2 * Real.exp B)) with hηd
  have hηpos : 0 < η := lt_min (by positivity) (by positivity)
  refine ⟨ρ₀, hρ₀, hρ₀1, η, hηpos, ?_⟩
  intro d a A P ε hε hεη N hfit hc hm L hA hball
  have hA' : AmplitudeDefinable N := hA
  -- the class lies in the near-root set
  have hcls : ∀ V curve start finish, ScalarSubarc P V curve start finish →
      (0 < N.amplitude (A.parameter V) ∧
        StaysIn (A := A) {x | |Real.log (swapRatio N x)| < ρ₀} V curve start finish) →
      StaysIn (A := A) (nearRootSet N ρ₀) V curve start finish := by
    intro V curve start finish _ h t ht
    refine ⟨?_, h.2 t ht⟩
    rw [amplitude_append N.amplitude]
    exact h.1
  by_cases hne : ∃ x, x ∈ P.region
  swap
  · refine ⟨[], fun V curve start finish hs _ => ?_⟩
    exact absurd ⟨_, hs.admissible start (left_mem_Icc.mpr hs.ordered.le)⟩ hne
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨ρ, r, hr, hρ, c, hcball⟩ := hball
  have hdom := (hcball x₀ hx₀).2.1
  have hrealc : ∀ x ∈ P.region,
      ‖complexify (N.factor.ordinary (fun j => x (Fin.castAdd 2 j))) - c‖ < ρ :=
    fun x hx => (hcball x hx).1
  have hBj : ∀ j, |(N.profiles.statePower j : ℝ)| ≤ B := fun j => abs_le_nrExp F (hfit.1.2 j)
  have hRr : 2 * R * Real.exp B ≤ r := by
    have h1 : R ≤ F.room / (64 * (F.analyticBound + 1) * Real.exp B) := min_le_right _ _
    have h2 : R * (64 * (F.analyticBound + 1) * Real.exp B) ≤ F.room :=
      (le_div_iff₀ (by positivity)).mp h1
    nlinarith [Real.exp_pos B]
  have hroom := nearRoot_larger_room N hρ hR hR8 hBj hRr hdom
  have hs₀ : 0 < R / ρ := div_pos hR hρ
  -- smallness of the annulus tolerance
  have hsmall : 64 * (F.analyticBound + 1) * Real.exp (2 * nrExp F) * ε ≤ ε' * F.room := by
    have h1 : ε ≤ ε' * F.room / (64 * (F.analyticBound + 1) * Real.exp (2 * B)) :=
      hεη.trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by positivity)).mp h1
    linarith
  have hεB : ε * Real.exp B < ε' := by
    have h1 : ε ≤ ε' / (2 * Real.exp B) := hεη.trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity)).mp h1
    nlinarith [Real.exp_pos B]
  have hpb := nearRoot_profile_bound N hρ₀1 hBj
  have hsb := nearRoot_state_bound N hρ₀1
  have hprofR : ∀ x ∈ P.region ∩ nearRootSet N ρ₀, ∀ j,
      |nrCoef N j (fun i => x (Fin.castAdd 2 i)) *
        Real.rpow (P.coordinate x).1 (nrRate N j : ℝ)| < R :=
    fun x hx j => (hpb x hx j).trans (hεB.trans_le (by linarith))
  have hstR : ∀ x ∈ P.region ∩ nearRootSet N ρ₀,
      |(P.coordinate x).2 / (N.amplitude (fun i => x (Fin.castAdd 2 i)) * (P.coordinate x).1) - 1|
        < R := fun x hx => (hsb x hx).trans_lt (by rw [hρ₀d]; linarith)
  have hroomR := nearRoot_room N hρ hR hrealc hprofR hstR
  have hprof : ∀ x ∈ (nearRootPiece N ρ₀ hA').region, ∀ j,
      |(nearRootProfiles N).value (fun i => x (Fin.castAdd 2 i))
        ((nearRootPiece N ρ₀ hA').coordinate x).1 1 j| < ε' := by
    intro x hx j
    show |(if nrRate N j = 0 then 0 else nrCoef N j (fun i => x (Fin.castAdd 2 i))) *
      Real.rpow (P.coordinate x).1 (((if nrRate N j = 0 then 1 else nrRate N j : ℚ)) : ℝ) *
      Real.rpow 1 ((0 : ℚ) : ℝ)| < ε'
    split_ifs with h0
    · simpa using hε'pos
    · rw [show Real.rpow (1 : ℝ) (((0 : ℚ)) : ℝ) = 1 by simp, mul_one]
      exact (hpb x hx j).trans hεB
  have hsimple := nearRoot_simple F N hfit hc hm hA' hρ₀ hρ₀1 (by rw [hρ₀d]; linarith) hε'16 hε
    hsmall hs₀ c R hR hroom
  set Q := nearRootPiece N ρ₀ hA' with hQd
  let box := nearRootBox N hc hm hA' hs₀ c R hR hroom hprof (fun x hx => hroomR x hx) hsimple
  have hpfit : box.profiles.FitsFrame (nearRootFrame F) := by
    refine ⟨hfit.1.1, fun j => ?_⟩
    show ((if nrRate N j = 0 then 1 else nrRate N j : ℚ), (0 : ℚ)) ∈
      insert (1, 0) (F.profilePowers.image fun q => (q.1 + q.2, 0))
    split_ifs with h0
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, hfit.1.2 j, rfl⟩)
  have hffit : box.factor.FitsFrame (nearRootFrame F) := by
    refine ⟨?_, ?_, ?_⟩
    · show N.factor.ordinaryCount + N.profiles.count + N.profiles.count + 1 ≤
        F.argumentCountBound + F.profileCountBound
      have h1 := hfit.2.1.1
      have h2 := hfit.1.1
      omega
    · show N.factor.field.bound + 2 ≤ F.analyticBound + 2
      linarith [hfit.2.1.2.1]
    · exact le_refl _
  have hclock : box.clockPower ∈ (nearRootFrame F).clockPowers := Finset.mem_singleton_self _
  have hsimple' : ∃ root : Space a → Space box.profiles.count → ℝ, (∀ x ∈ Q.region,
      let p := fun j : Fin a => x (Fin.castAdd 2 j)
      let X := box.profiles.value p (Q.coordinate x).1 1
      box.factor.value p X (root p X) = 0 ∧
      (nearRootFrame F).regularMargin ≤ |deriv (box.factor.value p X) (root p X)| ∧
      |(Q.coordinate x).2 - root p X| < ε' ∧
      box.factor.value p 0 (root p 0) = 0 ∧
      (nearRootFrame F).regularMargin ≤ |deriv (box.factor.value p 0) (root p 0)|) ∧
      ScalarRootProfileRoom Q box.profiles box.factor root (nearRootFrame F).regularMargin :=
    hsimple
  have hatlas : Q.HasLiteralChartAtlas := by
    refine ScalarIdentityPiece.HasLiteralChartAtlas.of_state_scaling (P := P) inter_subset_left
      N.amplitude 1 (fun x _ => ?_) ⟨L⟩
    show ((P.coordinate x).1, (P.coordinate x).2 /
        (N.amplitude (fun i => x (Fin.castAdd 2 i)) * (P.coordinate x).1)) = _
    simp
  have hcatQ := hcat d a A Q ε' hε'pos hε'η box hpfit hffit hclock hsimple' rfl hatlas
  exact (coversClass_of_sub_catalog (S := nearRootSet N ρ₀) rfl hcatQ).mono hcls

/-- Near the root: damped letters for `k > 0`, short passages for `k < 0`.
Source: 10-terminal.tex:404-416. -/
theorem comparable_near_root_cover (F : TerminalAnalyticFrame) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ ∃ η : ℝ, 0 < η ∧ ∀ {d a : ℕ} {A : PolynomialFieldFamily d a}
      {P : ScalarIdentityPiece A} {ε : ℝ}, 0 < ε → ε ≤ η →
      ∀ N : AnnulusData P ε, N.FitsFrame F → N.clockPower = 1 → N.statePower = 0 →
        LiteralChartPresentation P →
        Preparation.GloballySubanalyticOn P.region (fun x => N.amplitude (fun j => x (Fin.castAdd 2 j))) →
        (∃ ρ r : ℝ, F.room ≤ r ∧ OrdinaryBall N ρ r) →
        CoversClass P (StaysIn (A := A) {x | |Real.log (swapRatio N x)| < ρ₀}) := by
  obtain ⟨ρ₀, hρ₀, hρ₁, η₁, hη₁, hpos⟩ := comparable_near_root_positive_cover F
  obtain ⟨η₂, hη₂, hshort⟩ := annulus_short_cover F
  refine ⟨ρ₀, hρ₀, hρ₁, min (1 / 2) (min η₁ η₂), lt_min (by norm_num) (lt_min hη₁ hη₂), ?_⟩
  intro d a A P ε hε hη N hfit hc hm L hA hball
  have e0 : ε ≤ 1 / 2 := le_trans hη (min_le_left _ _)
  have e1 : ε ≤ η₁ := le_trans hη (le_trans (min_le_right _ _) (min_le_left _ _))
  have e2 : ε ≤ η₂ := le_trans hη (le_trans (min_le_right _ _) (min_le_right _ _))
  set δ : ℝ := Real.exp (-1) with hδd
  have hδ : 0 < δ := Real.exp_pos _
  set R := max δ δ⁻¹ with hRd
  have hR0 : 0 < R := lt_max_of_lt_left hδ
  set Λ := 2 / δ with hΛd
  have hΛ : 0 < Λ := by positivity
  have hR2 : 1 ≤ R ^ 2 * Real.exp Λ := by
    have hR1 : 1 ≤ R := le_trans (one_le_inv₀ hδ |>.mpr
      (by rw [hδd]; exact Real.exp_le_one_iff.mpr (by norm_num))) (le_max_right _ _)
    have h1 : 1 ≤ R ^ 2 := one_le_pow₀ hR1
    have h2 : 1 ≤ Real.exp Λ := Real.one_le_exp hΛ.le
    nlinarith
  refine (hpos hε e1 N hfit hc hm L hA hball).union
    (hshort hε e2 N hfit hc L Λ R (R ^ 2 * Real.exp Λ) hΛ hR0 hR2) ?_
  intro V curve start finish hs hst
  have hst' : start ∈ Icc start finish := left_mem_Icc.mpr hs.ordered.le
  have hfi' : finish ∈ Icc start finish := right_mem_Icc.mpr hs.ordered.le
  have hx := hs.admissible start hst'
  have hk : N.amplitude (A.parameter V) ≠ 0 := by
    have := N.amplitude_nonzero _ hx
    simpa using this
  rcases lt_or_gt_of_ne hk with hneg | hpos'
  · right
    have hband : ∀ t ∈ Icc start finish, δ ≤ ratioAt N V (curve t) ∧
        ratioAt N V (curve t) ≤ 1 / δ := by
      intro t ht
      have hxt := hs.admissible t ht
      have hr : 0 < ratioAt N V (curve t) := swapRatio_pos N _ hxt
      have hlog : |Real.log (ratioAt N V (curve t))| < ρ₀ := hst t ht
      have hl1 : -1 < Real.log (ratioAt N V (curve t)) := by
        have := (abs_lt.mp hlog).1; linarith
      have hl2 : Real.log (ratioAt N V (curve t)) < 1 := by
        have := (abs_lt.mp hlog).2; linarith
      constructor
      · rw [hδd, ← Real.exp_log hr]
        exact Real.exp_le_exp.mpr hl1.le
      · rw [hδd, one_div, ← Real.exp_neg, neg_neg, ← Real.exp_log hr]
        exact Real.exp_le_exp.mpr hl2.le
    have hcl : comparableClass δ (ratioAt N V (curve start)) (ratioAt N V (curve finish)) :=
      ⟨le_min (hband start hst').1 (hband finish hfi').1,
        max_le (hband start hst').2 (hband finish hfi').2⟩
    exact comparable_short N hm hδ V curve start finish hs hcl
      (comparable_negative_length e0 N hc hm hδ V curve start finish hs hneg hcl)
  · exact Or.inl ⟨hpos', hst⟩

end Hilbert16.PowerAnnuli
