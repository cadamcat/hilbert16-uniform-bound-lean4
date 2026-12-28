import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The selected first term through a scalar store

A store retains all previous arrays on the same ordinary base.
The first paired exponent, its real coefficient, and its finite
ordinary order consequently remain the same. Source:
`05-elimination.tex:48–58,254–269,687–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T U V : Type} {m n k M N K d e : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d+1) → RealPacketField U G N c} {Z : Fin (e+1) → RealPacketField V G N c}
  {B : PacketRegimeWitness (Y 0).core} {D : PacketRegimeWitness (Z 0).core}
  (H : StageHistory source Y B) (H' : StageHistory source Z D)

/-- The first exponent is determined by the paired array itself. -/
theorem firstExponent_of_same_array (i : Fin (d+1)) (j : Fin (e+1))
    (same : (Z j).core.tree.array = (Y i).core.tree.array)
    (nz : ¬ (Y i).core.tree.array.IsZero) (nz' : ¬ (Z j).core.tree.array.IsZero) :
    H'.endpoint.firstExponent j nz' = H.endpoint.firstExponent i nz := by
  have old := (first_paired_exponent (Y i).core nz).choose_spec
  have new := (first_paired_exponent (Z j).core nz').choose_spec
  apply le_antisymm
  · by_contra! h
    obtain ⟨sg,ne⟩ := old.1
    have zero := new.2 sg _ (lt_of_not_ge h)
    rw [same] at zero
    exact ne zero
  · by_contra! h
    obtain ⟨sg,ne⟩ := new.1
    rw [same] at ne
    exact ne (old.2 sg _ (lt_of_not_ge h))

/-- Transfer the complete finite first-term order to the stored
copy of the same original array. -/
theorem leadingOrder_of_same_array (i : Fin (d+1)) (j : Fin (e+1)) (r : ℕ)
    (same : (Z j).core.tree.array = (Y i).core.tree.array)
    (order : leadingOrder H.endpoint i r) : leadingOrder H'.endpoint j r := by
  obtain ⟨nz,g,an,coeff,lower,v,hv⟩ := order
  have nz' : ¬ (Z j).core.tree.array.IsZero := by rwa [same]
  have first := firstExponent_of_same_array H H' i j same nz nz'
  refine ⟨nz',g,an,?_ ,lower,v,hv⟩
  intro sign
  change ((Z j).core.tree.array sign).coeff (H'.endpoint.firstExponent j nz') = _
  rw [same,first]
  exact coeff sign

#print axioms firstExponent_of_same_array
#print axioms leadingOrder_of_same_array

end Hilbert16.CleanRoom.InductionCases
