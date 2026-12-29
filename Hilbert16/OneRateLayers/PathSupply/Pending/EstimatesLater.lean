import Hilbert16.PackageProofs.PathEstimates.Construction.CxBoundary
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.Uniform
import Hilbert16.PackageProofs.PathEstimates.HorizontalPhase
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.Shift
import Hilbert16.PackageProofs.UniformContours.SourceInputs.UniformRows
import Hilbert16.PackageProofs.RetainedContours.Construction.StartRestrictedGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.GoodUnique
import Mathlib.Data.NNReal.Basic
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint

/- Proof sketch. `⟨{ H with path_domain := fun j => (hmono j).trans (H.path_domain j), … }⟩`
where `hmono j : angularRange P j width start' ⊆ angularRange P j width start` (first
coordinate `start ≤ start' < z.re`); every `start < u` hypothesis follows from
`start' < u`; every `z ∈ angularRange … start'` from `hmono`. -/
/-- Path estimates from a start hold from every later start. -/
theorem PathEstimates.exists_later {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    (H : PathEstimates P D N width start) {start' : ℝ} (h : start ≤ start') :
    Nonempty (PathEstimates P D N width start') := by
  have hmono (j : Fin m) :
      angularRange P j width start' ⊆ angularRange P j width start := by
    intro z hz
    exact ⟨lt_of_le_of_lt h hz.1, hz.2⟩
  refine ⟨{ H with
    path_domain := fun j => (hmono j).trans (H.path_domain j)
    determination_domain := fun sign j =>
      (hmono j).trans (H.determination_domain sign j)
    positive := fun i u hu => H.positive i u (lt_of_le_of_lt h hu)
    first_bounds := fun i u hu => H.first_bounds i u (lt_of_le_of_lt h hu)
    gaps := fun i j u hij hu => H.gaps i j u hij (lt_of_le_of_lt h hu)
    rate_order := fun i j u hij hu => H.rate_order i j u hij (lt_of_le_of_lt h hu)
    adjacent_speed := fun i hi u hu =>
      H.adjacent_speed i hi u (lt_of_le_of_lt h hu)
    jets := fun i r u hr hrN hu => H.jets i r u hr hrN (lt_of_le_of_lt h hu)
    gap_jets := fun i j r u hij hr hrN hu =>
      H.gap_jets i j r u hij hr hrN (lt_of_le_of_lt h hu)
    second_small := fun i u hu => H.second_small i u (lt_of_le_of_lt h hu)
    angular_real := fun sign j i z hji hz =>
      H.angular_real sign j i z hji (hmono j hz)
    angular_imaginary := fun sign j i z hji hz =>
      H.angular_imaginary sign j i z hji (hmono j hz)
    angular_gap := fun sign j i l z hji hil hz =>
      H.angular_gap sign j i l z hji hil (hmono j hz)
    angular_speed := fun sign j i z hji hz =>
      H.angular_speed sign j i z hji (hmono j hz)
    vertical_real_speed := fun sign j i z hji hz =>
      H.vertical_real_speed sign j i z hji (hmono j hz)
    vertical_jets := fun sign j i r z hji hr hrN hz =>
      H.vertical_jets sign j i r z hji hr hrN (hmono j hz)
    vertical_gap_jets := fun sign j i l r z hji hil hr hrN hz =>
      H.vertical_gap_jets sign j i l r z hji hil hr hrN (hmono j hz)
    free_jets := fun j l r z hj rN hz =>
      H.free_jets j l r z hj rN (hmono j hz)
    exceptional := fun j hj power u hu =>
      H.exceptional j hj power u (lt_of_le_of_lt h hu)
    exceptional_speed := fun j hj u hu hconst =>
      H.exceptional_speed j hj u (lt_of_le_of_lt h hu) hconst
    horizontal_phase := fun sign j => (H.horizontal_phase sign j).imp fun _ =>
      Exists.imp fun _ hb z hz hU => hb z (hmono j hz) hU }⟩

end Hilbert16.OneRateLayers.PathSupply
