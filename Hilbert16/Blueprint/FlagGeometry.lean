import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
/-!
# Logarithmic flags and angular working rooms

The scales retain exact triangular identities. Angular rooms name their
entering collars, owning fringes and buffered sides separately. Quantitative
bounds belong to a finite request, while the free path and its lifted
logarithms remain fixed when the ordinary test changes.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- The sign of a lateral determination. -/
def lateralSign (sign : Bool) : ℝ := if sign then 1 else -1

def signedHeight (sign : Bool) (z : ℂ) : ℝ := lateralSign sign * z.im

def atHeight (sign : Bool) (u v : ℝ) : ℂ := u + Complex.I * (lateralSign sign * v)

/-- Fixed triangular coefficients and the independent free-node slots.
Source: 02-flags.tex:33–49. -/
structure FlagSignature (m k : ℕ) where
  freeNode : Fin k ↪o Fin m
  coefficient : Fin m → Fin m → ℝ
  triangular : ∀ i j, j ≤ i → coefficient i j = 0
  leading : ∀ i, i ∉ Set.range freeNode →
    ∃ j, i < j ∧ 0 < coefficient i j ∧ ∀ l, l < j → coefficient i l = 0

/-- A selected real sequence, with bounded backgrounds retained as coordinates.
Source: 02-flags.tex:17–49. -/
structure FlagSequence {m k : ℕ} (F : FlagSignature m k) where
  scale : ℕ → Space m
  positive : ∀ q i, 0 < scale q i
  diverges : ∀ i, Tendsto (fun q => scale q i) atTop atTop
  hierarchy : ∀ i j, i < j → Tendsto (fun q => scale q j / scale q i) atTop (𝓝 0)
  background : ℕ → Space m
  backgroundLimit : Space m
  background_converges : Tendsto background atTop (𝓝 backgroundLimit)
  exact_dependency : ∀ q i, i ∉ Set.range F.freeNode →
    Real.log (scale q i) = ∑ j, F.coefficient i j * scale q j + background q i

/-- Finite exponential-height comparability on a selected sequence. -/
def SameHeight {m k : ℕ} {F : FlagSignature m k} (A : FlagSequence F)
    (i j : Fin m) : Prop :=
  (∃ N : ℕ, ∀ᶠ q in atTop, A.scale q i ≤ (Real.exp^[N]) (A.scale q j)) ∧
  (∃ N : ℕ, ∀ᶠ q in atTop, A.scale q j ≤ (Real.exp^[N]) (A.scale q i))

/-- Fixed height-block comparisons persist under every further subsequence.
Source: 02-flags.tex:17–23,51–71,223–230. -/
def HeightSeparated {m k : ℕ} {F : FlagSignature m k} (A : FlagSequence F) : Prop :=
  ∀ i j, i < j → SameHeight A i j ∨
    ∀ N : ℕ, ∀ᶠ q in atTop, (Real.exp^[N]) (A.scale q j) < A.scale q i

/-- Saturation in every height block, stated for every dependent/free pair.
The extremal pair gives exactly the displayed cut condition in the source.
Source: 02-flags.tex:51–71. -/
def Saturated {m k : ℕ} {F : FlagSignature m k} (A : FlagSequence F) : Prop :=
  HeightSeparated A ∧
  ∀ i j, i ∉ Set.range F.freeNode → j ∈ Set.range F.freeNode → SameHeight A i j →
    i < j ∧ Tendsto (fun q => Real.log (A.scale q j) / Real.log (A.scale q i))
      atTop (𝓝 0)

/-- A fixed path of free logarithms, independent of the ordinary test.
Real reference backgrounds are specified independently of continuations; the real
reference data are smooth, not necessarily analytic.
Source: 02-flags.tex:288–364. -/
structure FreePath {m k : ℕ} (F : FlagSignature m k) where
  domain : Set ℂ
  domain_open : IsOpen domain
  start : ℝ
  ray : ∀ u, start < u → (u : ℂ) ∈ domain
  anchor : ℝ
  anchor_after_start : start < anchor
  freeLog : ℂ → ComplexSpace k
  freeLog_analytic : AnalyticOnNhd ℂ freeLog domain
  freeLog_real : ∀ u, start < u → ∀ i, (freeLog u i).im = 0
  referenceBackground : ℝ → Space m
  referenceBackground_smooth : ContDiff ℝ (⊤ : ℕ∞) referenceBackground
  referenceLog : Fin m → ℝ → ℝ
  referenceLog_smooth : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (referenceLog i)
  free_agreement : ∀ i u, start < u →
    referenceLog (F.freeNode i) u = (freeLog u i).re
  dependent_agreement : ∀ i u, start < u → i ∉ Set.range F.freeNode →
    referenceLog i u =
      ∑ j, F.coefficient i j * Real.exp (referenceLog j u) + referenceBackground u i
  smallestNode : Fin m
  smallest_last : smallestNode.val + 1 = m
  smallest_free : smallestNode ∈ Set.range F.freeNode
  smallest_log : ∀ u, start < u → referenceLog smallestNode u = Real.exp u
  uncappedAnchor : Fin m → Option ℝ
  uncapped_positive : ∀ i x, uncappedAnchor i = some x → 0 < x

namespace FreePath

variable {m k : ℕ} {F : FlagSignature m k}

def rate (P : FreePath F) (i : Fin m) (u : ℝ) : ℝ := deriv (P.referenceLog i) u

def scale (P : FreePath F) (i : Fin m) (u : ℝ) : ℝ := Real.exp (P.referenceLog i u)

def joinCost (P : FreePath F) (i : Fin m) (u : ℝ) : ℝ := P.scale i u / P.rate i u

/-- The exceptional constant is fixed on an individual path. -/
def exceptional (P : FreePath F) (i : Fin m) : ℝ :=
  match P.uncappedAnchor i with
  | none => 1
  | some x => Real.log (2 + x)

def enteringExceptional (P : FreePath F) (j : Fin m) : ℝ :=
  if h : 0 < j.val then P.exceptional ⟨j.val - 1, by omega⟩ else 0

end FreePath

/-- A common vanishing modulus on a full forward real range. -/
structure VanishingModulus where
  value : ℝ → ℝ
  nonnegative : ∀ u, 0 ≤ value u
  tends_zero : Tendsto value atTop (𝓝 0)

/-- The entire vector of current backgrounds, not one triangular coefficient.
Free logarithms retain their previously selected lifts in every band. Backgrounds and
logarithms are smooth on the band domain, as Taylor realizations of smooth real data are.
Source: 03-separation.tex:23–34; 04-calculus.tex:141–173; 02-flags.tex:352–364. -/
structure BandDetermination {m k : ℕ} {F : FlagSignature m k} (P : FreePath F) where
  domain : Set ℂ
  domain_open : IsOpen domain
  background : ℂ → ComplexSpace m
  background_smooth : ContDiffOn ℝ (⊤ : ℕ∞) background domain
  logarithm : Fin m → ℂ → ℂ
  logarithm_smooth : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (logarithm i) domain
  free_identity : ∀ z ∈ domain, ∀ i, logarithm (F.freeNode i) z = P.freeLog z i
  dependency_identity : ∀ z ∈ domain, ∀ i, i ∉ Set.range F.freeNode →
    logarithm i z = ∑ j, (F.coefficient i j : ℂ) * Complex.exp (logarithm j z) +
      background z i

namespace BandDetermination

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

def scale (B : BandDetermination P) (i : Fin m) (z : ℂ) : ℂ :=
  Complex.exp (B.logarithm i z)

def barrier (B : BandDetermination P) (j : Fin m) (A K : ℝ) (z : ℂ) : ℂ :=
  B.scale j z - (A : ℂ) * ∑ i ∈ Finset.univ.filter (j < ·), B.scale i z -
    B.scale j z / Complex.exp ((K : ℂ) * Complex.log (B.logarithm j z))

end BandDetermination

/-- Named angular regions, with room beyond the working side and both collars.
Source: 02-flags.tex:581–634; 03-separation.tex:114–147. -/
structure BandRoom (sign : Bool) where
  start : ℝ
  lower : ℝ → ℝ
  good : ℝ → ℝ
  side : ℝ → ℝ
  upper : ℝ → ℝ
  collarWidth : ℝ → ℝ
  sideWidth : ℝ → ℝ
  continuous_lower : Continuous lower
  continuous_good : Continuous good
  continuous_side : Continuous side
  continuous_upper : Continuous upper
  /-- The good contour is smooth past the start: it is a level set of the band
  phase, whose vertical derivative does not vanish there. Seam cutoffs track it.
  Source: 02-flags.tex:581–597; 03-separation.tex:280–284. -/
  smooth_good : ContDiffOn ℝ (⊤ : ℕ∞) good (Set.Ioi start)
  collar_positive : ∀ u, start < u → 0 < collarWidth u
  side_positive : ∀ u, start < u → 0 < sideWidth u
  collar_small : ∀ u, start < u → 0 < good u ∧ collarWidth u < good u / 4
  ordered : ∀ u, start < u →
    lower u < good u - collarWidth u ∧
    good u + collarWidth u < side u - sideWidth u ∧ side u + sideWidth u < upper u

namespace BandRoom

def domain {sign : Bool} (B : BandRoom sign) : Set ℂ :=
  {z | B.start < z.re ∧ B.lower z.re < signedHeight sign z ∧
    signedHeight sign z < B.upper z.re}

def collar {sign : Bool} (B : BandRoom sign) : Set ℂ :=
  {z ∈ B.domain | |signedHeight sign z - B.good z.re| < B.collarWidth z.re}

def fringe {sign : Bool} (B : BandRoom sign) : Set ℂ :=
  {z ∈ B.domain | B.good z.re - B.collarWidth z.re < signedHeight sign z ∧
    signedHeight sign z ≤ B.side z.re}

def nearSide {sign : Bool} (B : BandRoom sign) : Set ℂ :=
  {z ∈ B.domain | |signedHeight sign z - B.side z.re| < B.sideWidth z.re}

/-- The band proper: the part of the room at or below its own side. Packet
growth is asserted only here; above the side the room carries only the
retained polynomial buffer. Source: 03-separation.tex:115–118,149–153. -/
def belowSide {sign : Bool} (B : BandRoom sign) : Set ℂ :=
  {z ∈ B.domain | signedHeight sign z ≤ B.side z.re}

theorem fringe_subset_belowSide {sign : Bool} (B : BandRoom sign) :
    B.fringe ⊆ B.belowSide :=
  fun _ hz => ⟨hz.1, hz.2.2⟩

theorem belowSide_subset_domain {sign : Bool} (B : BandRoom sign) :
    B.belowSide ⊆ B.domain :=
  fun _ hz => hz.1

end BandRoom

/-- Quantitative geometry for one finite narrowing. A later narrowing can use
larger side weights and smaller powers inside the retained extra room.
Source: 02-flags.tex:581–774. -/
structure AngularGeometry {m k : ℕ} {F : FlagSignature m k} (P : FreePath F) where
  room : (sign : Bool) → Fin m → BandRoom sign
  commonStart : ℝ
  common_start : ∀ sign j, (room sign j).start = commonStart
  path_start : P.start ≤ commonStart
  determination : Bool → Fin m → BandDetermination P
  domain_inside : ∀ sign j, (room sign j).domain ⊆ (determination sign j).domain
  path_domain : ∀ sign j, (room sign j).domain ⊆ P.domain
  sideWeight : ℝ
  sideWeight_positive : 0 < sideWeight
  sideWeight_large : 2 ≤ sideWeight
  dependency_dominance : ∀ r j, 0 < F.coefficient r j →
    (∀ l, l < j → F.coefficient r l = 0) →
      2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ sideWeight
  sidePower : ℝ
  sidePower_lower : 2 ≤ sidePower
  sidePower_upper : sidePower ≤ 4
  epsilon : Fin m → ℝ
  epsilon_positive : ∀ j, 0 < epsilon j
  constant : ℝ
  constant_positive : 0 < constant
  bufferPower : ℕ
  error : VanishingModulus
  jetOrder : ℕ
  polylogPower : ℕ
  reference_diverges : ∀ j, Tendsto (P.referenceLog j) atTop atTop
  rate_diverges : ∀ j, Tendsto (P.rate j) atTop atTop
  gap_diverges : ∀ i j, i < j → Tendsto (fun u => P.referenceLog i u - P.referenceLog j u)
    atTop atTop
  reference_positive : ∀ sign j i u, (room sign j).start < u → 1 < P.referenceLog i u
  real_rate_bounds : ∀ sign j i u, (room sign j).start < u →
    P.referenceLog i u / constant ≤ P.rate i u ∧
      P.rate i u ≤ constant * P.referenceLog i u *
        (1 + Real.log (P.referenceLog i u)) ^ polylogPower
  real_rate_order : ∀ sign j i l u, (room sign j).start < u → i < l → P.rate l u < P.rate i u
  real_gap_bounds : ∀ sign j i l u, (room sign j).start < u → i < l →
    (P.referenceLog i u - P.referenceLog l u) / constant ≤ P.rate i u - P.rate l u ∧
      P.rate i u - P.rate l u ≤
        constant * (P.referenceLog i u - P.referenceLog l u) *
          (1 + Real.log (P.referenceLog i u - P.referenceLog l u)) ^ polylogPower
  relative_gap_speed : ∀ sign j (i : Fin m) (h : i.val + 1 < m) u,
    (room sign j).start < u →
    (P.rate i u - P.rate ⟨i.val + 1, h⟩ u) /
      (P.referenceLog i u - P.referenceLog ⟨i.val + 1, h⟩ u) ≤
        constant * P.rate ⟨i.val + 1, h⟩ u
  reference_jet_bounds : ∀ sign j i r u, 0 < r → r ≤ jetOrder →
    (room sign j).start < u →
    ‖realJet r (fun v => (P.referenceLog i v : ℂ)) u‖ ≤
      constant * P.referenceLog i u * (1 + Real.log (P.referenceLog i u)) ^ polylogPower
  gap_jet_bounds : ∀ sign j i l r u, i < l → 0 < r → r ≤ jetOrder →
    (room sign j).start < u →
    ‖realJet r (fun v => ((P.referenceLog i v - P.referenceLog l v : ℝ) : ℂ)) u‖ ≤
      constant * (P.referenceLog i u - P.referenceLog l u) *
        (1 + Real.log (P.referenceLog i u - P.referenceLog l u)) ^ polylogPower
  second_rate_small : ∀ sign j i u, (room sign j).start < u →
    |deriv (P.rate i) u| ≤ error.value u * (P.rate i u) ^ 2
  angular_width : ∀ sign j z, z ∈ (room sign j).domain →
    |z.im| ≤ constant / P.rate j z.re
  angular_real : ∀ sign j i z, j ≤ i → z ∈ (room sign j).domain →
    |((determination sign j).logarithm i z).re - P.referenceLog i z.re| ≤ error.value z.re
  angular_imaginary : ∀ sign j i z, j ≤ i → z ∈ (room sign j).domain →
    |((determination sign j).logarithm i z).im - z.im * P.rate i z.re| ≤
      error.value z.re * |z.im| * P.rate i z.re
  angular_gap : ∀ sign j i l z, j ≤ i → i < l → z ∈ (room sign j).domain →
    |((determination sign j).logarithm i z - (determination sign j).logarithm l z).im -
      z.im * (P.rate i z.re - P.rate l z.re)| ≤
      error.value z.re * |z.im| * (P.rate i z.re - P.rate l z.re)
  angular_speed : ∀ sign j i z, j ≤ i → z ∈ (room sign j).domain →
    |fderiv ℝ (fun w => ((determination sign j).logarithm i w).im) z Complex.I -
      P.rate i z.re| ≤ error.value z.re * P.rate i z.re
  /-- The vertical derivative of the real part of a controlled determination is
  small against the angular speed: `∂_v f_i(u + iv) = i Λ_i(u) + o(Λ_i(u))`.
  Source: 02-flags.tex:355–360,389–404,636–697. -/
  vertical_real_speed : ∀ sign j i z, j ≤ i → z ∈ (room sign j).domain →
    |fderiv ℝ (fun w => ((determination sign j).logarithm i w).re) z Complex.I| ≤
      error.value z.re * P.rate i z.re
  /-- Far out, the horizontal derivative of the own band phase `∂_u Im f_{j,j}` is at most
  exponential in the reference logarithm, with a constant and a threshold of its own.
  It gives the slope of the good contour, a level set of that phase.
  Source: 02-flags.tex:352–364,401–407 (controlled determinations, antiholomorphic defects);
  02-flags.tex:581–597,631–633 (losses `exp (C f_l)` are absorbed); 03-separation.tex:278–290;
  04-calculus.tex:116–119. -/
  horizontal_phase : ∀ sign j, ∃ c U : ℝ, ∀ z, z ∈ (room sign j).domain → U < z.re →
    |fderiv ℝ (fun w => ((determination sign j).logarithm j w).im) z 1| ≤
      Real.exp (c * P.referenceLog j z.re)
  free_path_jets : ∀ sign j l r z, j ≤ F.freeNode l → r ≤ jetOrder →
    z ∈ (room sign j).domain →
    ‖realJet r (fun u => Complex.exp (P.freeLog ((u : ℂ) + Complex.I * z.im) l)) z.re‖ ≤
      Real.exp (constant * P.referenceLog (F.freeNode l) z.re)
  collar_width_lower : ∀ sign j u, (room sign j).start < u →
    epsilon j / (constant * (P.rate j u) ^ 2) ≤ (room sign j).collarWidth u
  collar_width_upper : ∀ sign j u, (room sign j).start < u →
    (room sign j).collarWidth u ≤ constant * epsilon j / (P.rate j u) ^ 2
  /-- Every good collar is at most a quarter of the quadratic angular scale, so
  the collar keeps a cosine margin of order `ε_j / Λ_j`.
  Source: 02-flags.tex:585–590 (collars of fixed small multiples of the cosine
  margin); 03-separation.tex:1074–1079. -/
  collar_width_quarter : ∀ sign j u, (room sign j).start < u →
    (room sign j).collarWidth u ≤ epsilon j / (4 * (P.rate j u) ^ 2)
  side_width_lower : ∀ sign j u, (room sign j).start < u →
    1 / (constant * P.rate j u * (1 + P.referenceLog j u) ^ bufferPower) ≤
      (room sign j).sideWidth u
  rates_positive : ∀ sign j u, (room sign j).start < u → 0 < P.rate j u
  good_equation : ∀ sign j u, (room sign j).start < u →
    Real.cos (((determination sign j).logarithm j
      (atHeight sign u ((room sign j).good u))).im) = epsilon j / P.rate j u
  good_phase : ∀ sign j u, (room sign j).start < u →
    0 < lateralSign sign * ((determination sign j).logarithm j
      (atHeight sign u ((room sign j).good u))).im ∧
    lateralSign sign * ((determination sign j).logarithm j
      (atHeight sign u ((room sign j).good u))).im < Real.pi / 2
  sideDefining : Bool → Fin m → ℂ → ℂ
  side_equation : ∀ sign j u, (room sign j).start < u →
    (sideDefining sign j (atHeight sign u ((room sign j).side u))).re = 0
  side_approximation : ∀ sign j z, z ∈ (room sign j).domain →
    ‖sideDefining sign j z - (determination sign j).barrier j sideWeight sidePower z‖ ≤
      error.value z.re
  good_cost : ∀ sign j z, z ∈ (room sign j).collar →
    ((determination sign j).scale j z).re ≤ constant * epsilon j * P.joinCost j z.re
  retained_buffer : ∀ sign j i z, j ≤ i → z ∈ (room sign j).domain →
    P.scale i z.re / (1 + P.referenceLog i z.re) ^ bufferPower ≤
      ((determination sign j).scale i z).re
  side_buffer : ∀ sign j z, z ∈ (room sign j).fringe →
    sideWeight * (∑ i ∈ Finset.univ.filter (j < ·),
      ((determination sign j).scale i z).re) +
        P.scale j z.re / (constant * Real.rpow (P.referenceLog j z.re) (sidePower + 1)) ≤
      ((determination sign j).scale j z).re
  later_ratio : ∀ sign j i l z, j < i → i < l → z ∈ (room sign j).fringe →
    ((determination sign j).scale l z).re ≤
      error.value z.re * ((determination sign j).scale i z).re
  later_join_cost : ∀ sign j i z, j < i → z ∈ (room sign j).collar →
    |((determination sign j).scale i z).re| ≤ error.value z.re * P.joinCost j z.re
  exceptional_speed_bound : ∀ sign (j : Fin m) (h : 0 < j.val) z,
    z ∈ (room sign j).domain →
      Real.log (2 + P.rate ⟨j.val - 1, by omega⟩ z.re) ≤
        constant * P.enteringExceptional j +
          error.value z.re * ((determination sign j).scale j z).re
  exceptional_large_speed : ∀ sign (j : Fin m) (h : 0 < j.val) u,
    (room sign j).start < u → constant < P.enteringExceptional j →
      Real.exp (P.enteringExceptional j) * Real.exp (u - P.anchor) / constant ≤
        P.rate ⟨j.val - 1, by omega⟩ u
  entering_boundary : ∀ sign (j : Fin m) (h : 0 < j.val) u,
    commonStart < u → (room sign j).lower u =
      (room sign ⟨j.val - 1, by omega⟩).good u -
        (room sign ⟨j.val - 1, by omega⟩).collarWidth u
  contours_nested : ∀ sign (j : Fin m) (h : j.val + 1 < m) u,
    commonStart < u → (room sign j).side u + (room sign j).sideWidth u <
      (room sign ⟨j.val + 1, h⟩).good u - (room sign ⟨j.val + 1, h⟩).collarWidth u
  inward_positive : ∀ sign j z, z ∈ (room sign j).domain →
    signedHeight sign z < (room sign j).side z.re → 0 < (sideDefining sign j z).re
  inward_buffer : ∀ sign j z, z ∈ (room sign j).domain →
    signedHeight sign z ≤ (room sign j).side z.re →
    sideWeight * (∑ i ∈ Finset.univ.filter (j < ·), ((determination sign j).scale i z).re) +
      P.scale j z.re / (constant * Real.rpow (P.referenceLog j z.re) (sidePower + 1)) ≤
        ((determination sign j).scale j z).re
  entering_overlap : ∀ (sign : Bool) (j : Fin m) (h : 0 < j.val),
    (room sign ⟨j.val - 1, by omega⟩).collar ⊆ (room sign j).domain
  fringe_overlap : ∀ (sign : Bool) (j : Fin m) (h : j.val + 1 < m),
    (room sign j).fringe ⊆ (room sign ⟨j.val + 1, h⟩).domain
  root_ray : ∀ j : Fin m, j.val = 0 → ∀ (sign : Bool) (u : ℝ),
    (room sign j).start < u → (u : ℂ) ∈ (room sign j).domain
  /-- The central room of one side reaches below the real ray at most to the
  good contour of the other side, so its points there are read through the
  other lateral determination. Source: 03-separation.tex:276–277;
  02-flags.tex:581–634. -/
  first_lower : ∀ j : Fin m, j.val = 0 → ∀ (sign : Bool) (u : ℝ),
    commonStart < u → -(room sign j).lower u ≤ (room (!sign) j).good u

/-- A real pole lattice and its complex sweep, named before safe columns are
selected. Source: 02-flags.tex:842–877. -/
structure PoleSweep where
  value : ℂ → ℂ
  realValue : ℝ → ℝ
  offset : ℝ
  period : ℝ
  period_positive : 0 < period
  real_agreement : ∀ u : ℝ, value u = (realValue u : ℂ)

def PoleSweep.Safe (S : PoleSweep) (δ : ℝ) (z : ℂ) : Prop :=
  ∀ q : ℤ, δ ≤ ‖S.value z - ((S.offset + S.period * q : ℝ) : ℂ)‖

end Hilbert16.Blueprint
