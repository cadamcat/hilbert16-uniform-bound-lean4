import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FirstSourceCollection
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FirstSourceGeometry
/-!
# The actual coupled packet at the first selected join

The original pieces, literal interpolation and finite sources assemble
the coupled packet on its original domain. All sources are owned by its
outer band; the analytic central piece has no source to stop earlier.
Source: 03-separation.tex:174–205,270–294,1065–1116.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- The original first-child coupled packet assembled from its actual
pieces, cutoff, glued functions and exact finite source collection. -/
def leafFirstPacket (E : PacketEvaluation C T) (sign : Bool)
    (p : Fin m) (hp : p.val = 1) (hroot : C.firstBand ≤ p) (ell : Space m)
    (H : RateThreshold m) (hweight : 2 + ∑ j, |ell j| ≤ T.geometry.sideWeight)
    (piece : ∀ j : Fin m, j ≤ p → FormulaEvaluation E (coupledFormula sign j p ell)
      ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (hdomain : ∀ j : Fin m, j ≤ p → ∀ z ∈ T.admittedRegion H sign j .band,
      z ∈ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)
    (rule : ∀ j, SeamCutoff (T.geometry.room sign j).collar)
    (hleft : ∀ j z, z ∈ (T.geometry.room sign j).collar →
      signedHeight sign z ≤ (T.geometry.room sign j).good z.re → (rule j).value z = 0)
    (hright : ∀ j z, z ∈ (T.geometry.room sign j).collar →
      (T.geometry.room sign j).good z.re + (T.geometry.room sign j).collarWidth z.re / 2 ≤
        signedHeight sign z → (rule j).value z = 1)
    (value : ℂ → ℂ) (rate : Fin m → ℂ → ℂ)
    (hv : value = fun z => (1 - (rule C.firstBand).value z) *
      (piece C.firstBand hroot).jet [] z + (rule C.firstBand).value z * (piece p le_rfl).jet [] z)
    (hr : ∀ l, rate l = fun z => (1 - (rule C.firstBand).value z) *
      (T.geometry.determination sign C.firstBand).scale l z +
      (rule C.firstBand).value z * (T.geometry.determination sign p).scale l z)
    (hs : ∀ z ∈ coupledDomain T.geometry sign p, T.InWindow H z.re → ContDiffAt ℝ 1 value z)
    (ha : ∀ z ∈ coupledInterior T.geometry sign C.firstBand p ∩ coupledDomain T.geometry sign p,
      T.InWindow H z.re → AnalyticAt ℂ value z)
    (hl : ∀ j (hj : j ≤ p) z, z ∈ coupledClosedInterior T.geometry sign j p →
      z ∈ coupledDomain T.geometry sign p → T.InWindow H z.re → value =ᶠ[𝓝 z] (piece j hj).jet [])
    (hrs : ∀ l, ContDiffOn ℝ 1 (rate l) (coupledDomain T.geometry sign p))
    (hrl : ∀ l j, j ≤ p → ∀ z, z ∈ coupledClosedInterior T.geometry sign j p →
      rate l =ᶠ[𝓝 z] (T.geometry.determination sign j).scale l)
    (K c : ℝ) (hK : 0 < K) (hc : 0 < c)
    (hjoin : ∀ z ∈ (T.geometry.room sign C.firstBand).collar, T.InWindow H z.re →
      ‖(piece C.firstBand hroot).jet [] z - (piece p le_rfl).jet [] z‖ ≤
        K * Real.exp (-c * T.path.joinCost C.firstBand z.re))
    (count : ℕ) (source : Fin count → PacketSource E sign p H)
    (hsupport : ∀ q, Function.support (source q).value ⊆ (T.geometry.room sign p).domain)
    (hexact : ∀ z ∈ coupledDomain T.geometry sign p, T.InWindow H z.re →
      fderiv ℝ value z Complex.I - Complex.I * fderiv ℝ value z 1 = ∑ q, (source q).value z) :
    CoupledPacket E sign p ell H := by
  have hinner : ∀ j : Fin m, j < p → j = C.firstBand := by
    intro j hj
    apply Fin.ext
    have hfirst := C.firstBand_zero
    change j.val = C.firstBand.val
    change j.val < p.val at hj
    omega
  have hnext : ∀ (j : Fin m) (hj : j < p),
      (⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩ : Fin m) = p := by
    intro j hj
    apply Fin.ext
    change j.val + 1 = p.val
    change j.val < p.val at hj
    omega
  have hjet : ∀ (j l : Fin m) (hj : j ≤ p) (hl : l ≤ p), j = l →
      (piece j hj).jet [] = (piece l hl).jet [] := by
    intro j l hj hl h
    subst l
    rfl
  have hclosed : ∀ j z, z ∈ coupledInterior T.geometry sign j p →
      z ∈ coupledClosedInterior T.geometry sign j p := by
    intro j z hz
    exact ⟨hz.1, (fun h => (hz.2.1 h).le), fun h => (hz.2.2 h).le⟩
  exact {
    normalization_dominance := hweight
    piece := piece
    piece_domain := fun j hj z hz _ => hdomain j hj z hz
    value := value
    smooth := hs
    central_holomorphic := ha
    interior_identity := fun j hj z hz hd hw => (hl j hj z (hclosed j z hz) hd hw).self_of_nhds
    closed_interior_local := fun j hj z hz => hl j hj z hz
    joinRule := fun j _ => rule j
    join_left := by
      intro j _ z hz h
      exact hleft j z hz (by
        have := (T.geometry.room sign j).collar_positive z.re hz.1.1
        linarith)
    join_right := fun j _ z hz h => hright j z hz h
    interpolation := by
      intro j hj z _ _ _
      rw [hjet j C.firstBand hj.le hroot (hinner j hj),
        hjet _ p _ le_rfl (hnext j hj), hinner j hj, hv]
    rate := rate
    rate_smooth := fun l _ => hrs l
    rate_piece := fun j hj l z _ hz _ => (hrl l j hj z (hclosed j z hz)).self_of_nhds
    rate_interpolation := by
      intro j hj l z _ _ _
      rw [hnext j hj, hinner j hj, hr l]
    closed_rate_local := fun j hj l z _ hz _ => hrl l j hj z hz
    cover := leaf_first_coupled_cover T.geometry sign C.firstBand p C.firstBand_zero hp
    joinConstant := K
    joinConstant_positive := hK
    joinPrecision := c
    joinPrecision_positive := hc
    join_error := by
      intro j hj z hz hu
      have h := hinner j hj
      rw [hjet j C.firstBand hj.le hroot h, hjet _ p _ le_rfl (hnext j hj)]
      rw [h] at hz
      rw [h]
      exact hjoin z hz hu
    sourceCount := count
    sourceBand := fun _ => p
    sourceBand_le := fun _ => le_rfl
    source := source
    source_in_band := hsupport
    source_stops_at_join := fun _ _ _ h => (lt_irrefl p h).elim
    exact_defect := hexact }

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
