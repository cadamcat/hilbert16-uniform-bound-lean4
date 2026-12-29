import Hilbert16.OrdinaryPacketPackages.Affine.Rooms
import Hilbert16.OrdinaryPacketPackages.Affine.DatumSource
/-! # The original real targets of an affine change -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}

variable {b : Space n} (c : Space n) (L : Space n ≃L[ℝ] Space n)

theorem affineOrdinaryMap_sub (t : Space n) :
    affineOrdinaryMap b c L t - b = L (t - c) := by
  simp only [affineOrdinaryMap, map_sub]
  abel

/-- An old representative at the transported point, from a representative of
the pulled-back function. -/
def unpullRep {f : LiftedFunction Tag (n + k)} {lift : Tag} {x : Space (n + k)}
    (r : RepresentativeAt (affinePull b c L f) lift (fun j => (x j : ℂ))) :
    RepresentativeAt f lift (fun j => (affinePacketInput k b c L x j : ℂ)) where
  representative := r.representative
  contains := by
    have h : complexAffinePacketInput k b c L (fun j => (x j : ℂ)) ∈ f.domain r.representative :=
      r.contains
    rwa [complexAffinePacketInput_real] at h
  same_lift := r.same_lift

theorem unpullRep_value {f : LiftedFunction Tag (n + k)} {lift : Tag} {x : Space (n + k)}
    (r : RepresentativeAt (affinePull b c L f) lift (fun j => (x j : ℂ))) :
    (unpullRep c L r).value = r.value := by
  change f.value r.representative _ = f.value r.representative
    (complexAffinePacketInput k b c L (fun j => (x j : ℂ)))
  rw [complexAffinePacketInput_real]

private theorem representativeAt_value_of_eq {s : ℕ} {f g : LiftedFunction Tag s}
    {lift : Tag} {x : ComplexSpace s} (h : f = g) (r : RepresentativeAt f lift x) :
    (h ▸ r : RepresentativeAt g lift x).value = r.value :=
  RepresentativeAt.cast_value h r

/-- New targets are old targets after the affine change. -/
def affineTargets (P : AffineDatumSource Tag F n b)
    {W : PacketRequest m n k b} {W' : PacketRequest m n k c}
    (hW : ∀ t : Space n, (fun j => (t j : ℂ)) ∈ W'.ordinary.smaller →
      (fun j => (affineOrdinaryMap b c L t j : ℂ)) ∈ W.ordinary.smaller)
    (T : PacketTargets (affineCore b c L P.core) W') : PacketTargets P.core W :=
  have hb : T.firstBand = P.core.firstBand :=
    Fin.ext (T.firstBand_zero.trans P.core.firstBand_zero.symm)
  have hlog : ∀ j, (affineCore b c L P.core).logarithm true T.firstBand j =
      affinePull b c L (P.core.logarithm true P.core.firstBand j) :=
    fun j => by rw [hb]; rfl
  have hbg : ∀ j, (affineCore b c L P.core).background true T.firstBand j =
      affinePull b c L (P.core.background true P.core.firstBand j) :=
    fun j => by rw [hb]; rfl
  { firstBand := P.core.firstBand
    firstBand_zero := P.core.firstBand_zero
    point := fun q => affinePacketInput k b c L (T.point q)
    point_admissible := fun q => T.point_admissible q
    lift := T.lift
    lift_real := T.lift_real
    central := fun q => unpullRep c L (T.central q)
    logarithm := fun q j => unpullRep c L (hlog j ▸ T.logarithm q j)
    background := fun q j => unpullRep c L (hbg j ▸ T.background q j)
    logarithm_real := fun q j => by
      rw [unpullRep_value, representativeAt_value_of_eq]
      exact T.logarithm_real q j
    background_real := fun q j => by
      rw [unpullRep_value, representativeAt_value_of_eq]
      exact T.background_real q j
    ordinary_range := fun q => by
      have h := hW _ (T.ordinary_range q)
      rwa [← affinePacketInput_ordinary_block] at h
    flag := T.flag
    flag_saturated := T.flag_saturated
    flag_scale := fun q j => by
      rw [unpullRep_value, representativeAt_value_of_eq]
      exact T.flag_scale q j
    flag_background := fun q j => by
      rw [unpullRep_value, representativeAt_value_of_eq]
      exact T.flag_background q j }

end Hilbert16.OrdinaryPacketPackages
