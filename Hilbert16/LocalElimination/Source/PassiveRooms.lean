import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.MixedLayers.SmallCentralPassage.Defs
import Hilbert16.CleanRoom.PrimitiveRoomSlice
import Hilbert16.MixedLayers.Weighted.Pending.FastCentralReference
import Hilbert16.MixedLayers.Weighted.Pending.SmallCentralReference
/-! # The real domains of primitive occurrences on passive insertions

For an old occurrence, the new free variables do not enter the
primitive arguments. Its real tests are invariant on the fibers
of the projection to the retained free variables, even after
taking the interior. This permits any radii already available
on these fibers of the new flag chart.
Source: `04-calculus.tex:1107–1125`, `05-elimination.tex:84–98,593–605`,
`11-counting.tex:838–894`. -/

noncomputable section

namespace Hilbert16.PrimitiveRooms

open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers Hilbert16.MixedLayers Hilbert16.AdditiveA
open scoped Topology

variable {m n k r a : ℕ} {F : FlagSignature m k} {b : Space n}
  {D : RealFlagCoordinates F n b} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {old : Fin r ↪o Fin k} {radius : ℕ → ℝ}

/-- The free room of the chosen dispersal keeps a unit ball in
all unused coordinates whenever the parent has that ball.
Source: `04-calculus.tex:1107–1125`, `05-elimination.tex:84–98,636–673`,
`11-counting.tex:881–894`. -/
def PreservesSlice (A : PrimitiveFlagMap model D) (V : Set (Space k)) : Prop :=
  ∀ {l : ℕ} (keep : Fin l ↪o Fin k), passive A keep →
    slice D keep (fun _ => 1) D.freeDomain → slice D keep (fun _ => 1) V

theorem interior_slice {p : Space k → Prop}
    (stored : slice D old radius D.freeDomain)
    (ref : ∀ᶠ q in atTop, (fun j => D.reference q (Fin.natAdd n j)) ∈
      interior {s | s ∈ D.freeDomain ∧ p s})
    (fixed : ∀ s ∈ D.freeDomain, ∀ v ∈ D.freeDomain,
      (∀ j, s (old j) = v (old j)) → p s → p v) :
    slice D old radius (interior {s | s ∈ D.freeDomain ∧ p s}) := by
  filter_upwards [stored,ref] with q enough near s hs same
  let z : Space k := fun j => D.reference q (Fin.natAdd n j)
  let move : Space k → Space k := fun v => v - s + z
  have shift : Tendsto move (𝓝 s) (𝓝 z) := by
    have cont : Continuous move := by unfold move; fun_prop
    simpa only [move,sub_self,zero_add] using cont.tendsto s
  rw [mem_interior_iff_mem_nhds] at near ⊢
  filter_upwards [D.free_open.mem_nhds (enough _ hs same),shift.eventually near] with v hv h
  refine ⟨hv, fixed (move v) h.1 v hv ?_ h.2⟩
  intro j
  simp only [move,Pi.add_apply,Pi.sub_apply,z,same,sub_add_cancel]

variable {S : MixedSpec} {C : MixedCertificate K S} {A : PrimitiveFlagMap (.mixed S C) D}
  {E : FlagChartExtension D}

theorem clock_at_real (Y : MixedChartData A E) (i : Fin 2)
    {t : Space n} (ht : t ∈ ball b E.radius) {s : Space k} (hs : s ∈ D.freeDomain) :
    flagComplexClock E (A.clockExpression i) (Y.clock i) (complexify (Fin.append t s)) =
      ((PrimitiveCertificate.mixed S C).clock i (A.arguments (Fin.append t s)) : ℂ) := by
  have inside : Fin.append t s ∈ D.domain :=
    ⟨by simpa only [Fin.append_left] using E.ball_inside (Metric.ball_subset_closedBall ht),
      by simpa only [Fin.append_right] using hs⟩
  have hx : Fin.append t s ∈ flagRealDomain E D.freeDomain :=
    ⟨by simpa only [Fin.append_left] using ht,by simpa only [Fin.append_right] using hs⟩
  rw [A.clock_identity _ inside]
  have real (expr : ClockExpression D A.primaryCount A.primary)
      (o : FlagOrdinaryExtension E (clockOrdinaryPart expr)) :
      flagComplexClock E expr o (complexify (Fin.append t s)) = (expr.eval (Fin.append t s) : ℂ) := by
    have ord : complexOrdinaryPart (complexify (Fin.append t s)) = complexify t := by
      funext j
      simp only [complexOrdinaryPart,complexify,Fin.append_left]
    rw [flagComplexClock,flagScales_real_at_local E hx,ord,o.real_agreement t ht]
    cases expr <;> simp [clockCoefficients,clockOrdinaryPart,ClockExpression.eval,
      PrimaryCombination.eval,complexify]
  exact real _ _

theorem point_fixed (Y : MixedChartData A E) (keep : passive A old)
    {t : Space n} (ht : t ∈ ball b E.radius) {s v : Space k}
    (hs : s ∈ D.freeDomain) (hv : v ∈ D.freeDomain) (same : ∀ j, s (old j) = v (old j)) :
    Y.point (complexify (Fin.append t s)) = Y.point (complexify (Fin.append t v)) := by
  have ord (x : Space k) : complexOrdinaryPart (complexify (Fin.append t x)) = complexify t := by
    funext j
    simp only [complexOrdinaryPart,complexify,Fin.append_left]
  rw [MixedChartData.point,MixedChartData.point,clock_at_real Y 0 ht hs,clock_at_real Y 1 ht hs,
    clock_at_real Y 0 ht hv,clock_at_real Y 1 ht hv,ord,ord,
    keep t (E.ball_inside (Metric.ball_subset_closedBall ht)) s hs v hv same]

theorem comparable_slice {G : MixedTreeCoefficients S} {c₀ : ℝ} (P : MixedComparablePassage G c₀)
    (Y : MixedChartData A E) (keep : passive A old)
    (ref : ∀ᶠ q in atTop, (fun j => D.reference q (Fin.natAdd n j)) ∈ mixedFreeDomain P Y)
    (room : slice D old radius D.freeDomain) : slice D old radius (mixedFreeDomain P Y) := by
  apply interior_slice room ref
  intro s hs v hv same valid t ht
  have ord : complexOrdinaryPart (complexify (Fin.append t v)) =
      complexOrdinaryPart (complexify (Fin.append t s)) := by
    funext j
    simp only [complexOrdinaryPart,complexify,Fin.append_left]
  rw [mixedCentralDomain,mem_ofPred_eq,ord,← point_fixed Y keep ht hs hv same]
  exact valid t ht

theorem small_slice {G : MixedTreeCoefficients S} (P : MixedSmallPassage G)
    {g : MixedUnbalancedGeometry A 0} (κ : MixedSmallConstants g G)
    (keep : passive A old) (room : slice D old radius D.freeDomain) :
    slice D old radius (smallFreeDomain P κ) := by
  apply interior_slice room (smallCentral_reference P g κ)
  intro s hs v hv same valid t ht
  have ord : complexOrdinaryPart (complexify (Fin.append t v)) =
      complexOrdinaryPart (complexify (Fin.append t s)) := by
    funext j
    simp only [complexOrdinaryPart,complexify,Fin.append_left]
  have ht' : t ∈ ball b (fastExtension D).radius :=
    Metric.ball_subset_ball (min_le_left _ _) ht
  rw [smallCentralDomain,mem_ofPred_eq,ord,← point_fixed (fastChartData A) keep ht' hs hv same]
  exact valid t ht

theorem fast_slice (P : MixedFastPassage S)
    {g : MixedUnbalancedGeometry A 1} {Φ : MixedFastChartLibrary S} (κ : MixedFastConstants g Φ)
    (keep : passive A old) (room : slice D old radius D.freeDomain) :
    slice D old radius (fastFreeDomain P κ) := by
  apply interior_slice room (fastCentral_reference P g κ)
  intro s hs v hv same valid t ht
  have ord : complexOrdinaryPart (complexify (Fin.append t v)) =
      complexOrdinaryPart (complexify (Fin.append t s)) := by
    funext j
    simp only [complexOrdinaryPart,complexify,Fin.append_left]
  have ht' : t ∈ ball b (fastExtension D).radius :=
    Metric.ball_subset_ball (min_le_left _ _) ht
  rw [fastCentralDomain,mem_ofPred_eq,ord,← point_fixed (fastChartData A) keep ht' hs hv same]
  exact valid t ht

theorem slice_intersection {ι : Type} [Finite ι] {V : ι → Set (Space k)}
    (good : ∀ i, slice D old radius (V i)) : slice D old radius (⋂ i, V i) := by
  unfold slice at *
  filter_upwards [eventually_all.mpr good] with q h s near fixed
  exact mem_iInter.mpr fun i => h i s near fixed

end Hilbert16.PrimitiveRooms
