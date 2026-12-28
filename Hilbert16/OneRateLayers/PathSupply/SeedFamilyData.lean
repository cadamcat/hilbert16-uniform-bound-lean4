import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.AngularControlsAnchorStarts
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.PathEstimates
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.Tail
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartRooms
import Hilbert16.OneRateLayers.PathSupply.Interpolant
import Hilbert16.OneRateLayers.PathSupply.OnPath.PathEstimates
import Hilbert16.OneRateLayers.PathSupply.Pending.AnchorFree
import Hilbert16.OneRateLayers.PathSupply.Pending.EstimatesLater
import Hilbert16.OneRateLayers.PathSupply.Pending.EvalCongr
import Hilbert16.OneRateLayers.PathSupply.Pending.ExpInterpolantConstraint
import Hilbert16.OneRateLayers.PathSupply.Pending.ExpInterpolantNear
import Hilbert16.OneRateLayers.PathSupply.Pending.GeometryChartCutReal
import Hilbert16.OneRateLayers.PathSupply.Pending.KindDiverges
import Hilbert16.OneRateLayers.PathSupply.Pending.KindTail
import Hilbert16.OneRateLayers.PathSupply.Pending.OrdinaryRoomBound
import Hilbert16.OneRateLayers.PathSupply.Pending.SeedJets
import Hilbert16.OneRateLayers.PathSupply.Pending.SeedOrdinaryTest
import Hilbert16.OneRateLayers.PathSupply.Pending.SmallestFree
import Hilbert16.OneRateLayers.PathSupply.Pending.StandardThreshold
import Hilbert16.OneRateLayers.PathSupply.SeedContours
import Hilbert16.OneRateLayers.PathSupply.SeedKinds
import Hilbert16.OneRateLayers.PathSupply.Seeds
/-!
# Seed families from chart variations

Chart variations of every order on the seed paths give the seed family of a
planned request: uniform estimates and contours of the working order whose
rooms start at `anchor - backstep - 3`, the chart cut, the paths restricted to
the start of their rooms, exponential ordinary tests on strips of half width
one, evaluations from the chart coverage on late members, and selected chart
paths from the per-path estimates of every later order.

Source: `02-flags.tex:288–407,581–774`; `03-separation.tex:78–112,1335–1374`;
`04-calculus.tex:34–77,90–158,704–794`; `05-elimination.tex:724–727`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- The join margin ceilings of seed families: the request's ceilings capped at one half. -/
def seedCeiling (W : PacketRequest m n k b) (j : Fin m) : ℝ :=
  min (W.maximumJoinEpsilon j) (1 / 2)

theorem seedCeiling_pos (W : PacketRequest m n k b) (j : Fin m) : 0 < seedCeiling W j :=
  lt_min (W.maximumJoinEpsilon_positive j) (by norm_num)

section Context

variable {Tag : Type} {Cr : PacketCore Tag F n b} {W : PacketRequest m n k b}
  {T : PacketTargets Cr W}

/-- Per-path estimates of every order on a chart supply path, for the chart determination,
from any start on. Source: `04-calculus.tex:36–39`; `02-flags.tex:366–407`. -/
theorem seed_estimates (Sup : ChartVariationSupply E (seedPaths T) (seedOrdinary T))
    (q : ℕ) (hq : Sup.first ≤ q) (N' : ℕ) (S₀ : ℝ) :
    ∃ S, S₀ ≤ S ∧ Nonempty (PathEstimates (Sup.path q)
      (fun _ _ => chartDetermination E (Sup.path q) (seedOrdinary T q) (Sup.region q)
        (Sup.region_open q) (Sup.analytic q)) N' Sup.width S) := by
  obtain ⟨J', -, hon⟩ := Packages.flag_path_estimates_on_path_proof T.flag_saturated
    (seedBackstep_pos W).le (seedPaths T) N'
  obtain ⟨V', hV'w, hV'p, hV'f, hV'd⟩ := Sup.variations J'
  obtain ⟨S, -, ⟨H⟩⟩ := hon V' q (by rw [hV'f]; exact hq)
  rw [hV'w] at H
  have key : ∀ (Q : FreePath F), Q = Sup.path q → ∀ D' : Bool → Fin m → BandDetermination Q,
      (∀ sign j, D' sign j = chartDetermination E Q (seedOrdinary T q) (Sup.region q)
        (Sup.region_open q) (Sup.analytic q)) →
      PathEstimates Q D' N' Sup.width S →
      PathEstimates (Sup.path q) (fun _ _ => chartDetermination E (Sup.path q) (seedOrdinary T q)
        (Sup.region q) (Sup.region_open q) (Sup.analytic q)) N' Sup.width S := by
    rintro Q rfl D' hD' H
    have hD : D' = fun _ _ => chartDetermination E (Sup.path q) (seedOrdinary T q) (Sup.region q)
        (Sup.region_open q) (Sup.analytic q) := funext fun sign => funext fun j => hD' sign j
    subst hD
    exact H
  have H' := key (V'.path q) (by rw [hV'p]) (V'.determination q) (hV'd q) H
  obtain ⟨H''⟩ := Hilbert16.OneRateLayers.PathSupply.PathEstimates.exists_later H' (le_max_left S S₀)
  exact ⟨max S S₀, le_max_right _ _, ⟨H''⟩⟩

/-- Controlled chart backgrounds of every order on a chart supply path, from any start on.
Source: `02-flags.tex:338–364,389–406`; `04-calculus.tex:141–173`. -/
theorem seed_backgrounds (Sup : ChartVariationSupply E (seedPaths T) (seedOrdinary T))
    (q : ℕ) (hq : Sup.first ≤ q) (N' : ℕ) (S₀ : ℝ) :
    ∃ S, S₀ ≤ S ∧ ∀ (j l : Fin m), ∃ c : ControlledBackground N',
      angularRange (Sup.path q) j Sup.width S ⊆ c.domain ∧
      Set.EqOn c.value (fun z => E.background (seedOrdinary T q z) l)
        (angularRange (Sup.path q) j Sup.width S) ∧
      ∀ u, c.reference u = ((Sup.path q).referenceBackground u l : ℂ) := by
  obtain ⟨V', hV'w, hV'p, hV'f, hV'd⟩ := Sup.variations N'
  refine ⟨max S₀ ((Sup.path q).anchor - seedBackstep W), le_max_left _ _,
    fun j l => ⟨V'.background q true j l, ?_, ?_, ?_⟩⟩
  · have hmono : angularRange (Sup.path q) j Sup.width (max S₀ ((Sup.path q).anchor -
        seedBackstep W)) ⊆ angularRange (V'.path q) j V'.width ((V'.path q).anchor -
          seedBackstep W) := by
      rw [hV'p, hV'w]
      intro z hz
      exact ⟨lt_of_le_of_lt (le_max_right _ _) hz.1, hz.2⟩
    exact hmono.trans (V'.background_domain q (by rw [hV'f]; exact hq) true j l)
  · intro z hz
    have hmono : z ∈ angularRange (V'.path q) j V'.width ((V'.path q).anchor -
        seedBackstep W) := by
      rw [hV'p, hV'w]
      exact ⟨lt_of_le_of_lt (le_max_right _ _) hz.1, hz.2⟩
    rw [V'.current_background q (by rw [hV'f]; exact hq) true j l hmono, hV'd q true j]
    rfl
  · intro u
    rw [V'.real_background q true j l u, hV'p]

/-- A chart supply path with the domain of its seed path is a selected chart path.
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77`; `02-flags.tex:366–407`. -/
theorem exists_seedContext (Sup : ChartVariationSupply E (seedPaths T) (seedOrdinary T))
    (q : ℕ) (hq : Sup.first ≤ q) (hdom : (Sup.path q).domain = ((seedPaths T).path q).domain)
    (hfree : (Sup.path q).freeLog = ((seedPaths T).path q).freeLog) :
    ∃ Cx : ChartPathContext E (Sup.path q) (seedOrdinary T q), Cx.region = Sup.region q := by
  classical
  have hrate := seedRate_spec W
  have hδpos : 0 < seedRate W / (1 + |((seedPaths T).path q).anchor|) :=
    div_pos hrate.1 (by positivity)
  refine ⟨{ region := Sup.region q
            region_open := Sup.region_open q
            analytic := Sup.analytic q
            width := Sup.width
            width_large := Sup.width_large
            estimates := fun N' S₀ => seed_estimates Sup q hq N' S₀
            backgrounds := fun N' S₀ => seed_backgrounds Sup q hq N' S₀
            ordinary := fun N' S₀ => ?_
            ordinary_near := fun U hU hb => ?_
            smallest_free := explicit_smallestFree (seedPaths T) q (Sup.path q) hdom hfree }, rfl⟩
  · obtain ⟨O, hOv, hOs, -, hOd, -⟩ := exists_expInterpolant_test_at b
      (fun j => T.point ((seedPaths T).subsequence q) (Fin.castAdd k j)) hδpos
      ((seedPaths T).path q).anchor N' S₀
    refine ⟨O, hOv, le_of_eq hOs.symm, ?_⟩
    rw [hOd]
    exact fun z hz => Sup.region_strip q hz.2
  · obtain ⟨S, hS⟩ := expInterpolant_near b
      (fun j => T.point ((seedPaths T).subsequence q) (Fin.castAdd k j)) hδpos
      ((seedPaths T).path q).anchor U hU hb
    exact ⟨S, 1, one_pos, fun z hz him => ⟨Sup.region_strip q him, hS z hz him⟩⟩

end Context

set_option hygiene false in
/-- The working request of a planned request (local notation). -/
local notation "𝒲" => (X.plan R).working

set_option hygiene false in
/-- The seed backstep of the working request (local notation). -/
local notation "𝔅" => seedBackstep (X.plan R).working

/-- Every threshold of seed comparisons is ready on the full estimate ranges of a tail of
controlled variations. -/
theorem seed_tail_ready {A' : FlagSequence F} {B : ℝ} {X₀ : ExplicitFlagPaths A' B} {J : ℕ}
    (V : ControlledPathVariations X₀ J) (hA : Saturated A') (hJ : 1 ≤ J) (H : RateThreshold m)
    (hH : ∀ e ∈ H.comparisons, StandardKind e.1) :
    Hilbert16.FlagPaths.Tail (Hilbert16.FlagPaths.startOf V)
      (fun q u => H.Ready (V.path q) u) := by
  haveI : Finite {e | e ∈ H.comparisons} := (List.finite_toSet H.comparisons).to_subtype
  have h := Hilbert16.FlagPaths.Tail.all (s := Hilbert16.FlagPaths.startOf V)
    (fun e : {e | e ∈ H.comparisons} =>
      standardKind_tail_large V hA hJ (hH e.1 e.2) e.1.2)
  exact h.mono fun q u _ hq e he => hq ⟨e, he⟩

end Hilbert16.OneRateLayers.PathSupply
