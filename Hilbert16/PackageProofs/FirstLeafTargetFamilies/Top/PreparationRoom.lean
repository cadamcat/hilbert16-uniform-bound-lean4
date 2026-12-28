import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CoefficientRoom
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FiniteItemRoom
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SeedRequest
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# A fixed ordinary room for the finite terminal calculation

The seed request and compact coefficient room are chosen before the history
family. The same compact room supports every fixed finite child domain and
the vanishing of the earlier terminal representatives.
Source: 03-separation.tex:91–112,1118–1166,1288–1299,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Select the compact room and a planned seed without retained joins from
the original packet data. All finite domain choices precede the family.
Source: 03-separation.tex:91–112,1118–1166,1288–1299,1335–1374. -/
theorem exists_first_leaf_preparation_room (C : PacketCore Tag F n b) (D : PacketData C)
    (ν : Retest.FlagExponent m) (first : FirstPairedExponent C ν) :
    let p := packetLastBand C
    let ell := exponentCoordinates m ν
    let a := ell p
    ∃ (R₀ : PacketRequest m n k b) (K : Set (ComplexSpace n)),
      (D.plan R₀).working.retainedJoins = ∅ ∧ IsCompact K ∧
      K ∈ 𝓝 (fun j => (b j : ℂ)) ∧
      (D.plan R₀).working.ordinary.larger ⊆ K ∧
      K ⊆ (C.coefficient true ell).domain ∧
      (∀ sign c, (c = a ∨ c ∈ C.tree.children sign p (prefixCoefficients ell p)) →
        c ≤ max 0 (childBudget a) + 1 →
        K ⊆ (C.coefficient sign (Function.update ell p c)).domain) ∧
      (∀ c ∈ earlierChildSet C p ell a, ∀ sign t, t ∈ K →
        (C.coefficient sign (Function.update ell p c)).value t = 0) ∧
      (∀ (q l : Fin m) sign c, c ∈ (C.backgroundAtlas l).tree.children sign p 0 →
        c ≤ max 0 (childBudget (ell q)) + 1 →
        K ⊆ (C.coefficient sign (Function.update (0 : Space m) p c)).domain) ∧
      ∀ U ∈ firstLeafItemDomains C ell, K ⊆ U := by
  classical
  dsimp only
  obtain ⟨r, hr, hcoeff, hearlier, hbackground⟩ := exists_terminal_coefficient_room C ν first
  obtain ⟨ρ, hρ, hρr, hitems⟩ := first_leaf_item_radius C (exponentCoordinates m ν) r hr
  let K : Set (ComplexSpace n) := Metric.closedBall (fun j => (b j : ℂ)) ρ
  have hsub : K ⊆ Metric.closedBall (fun j => (b j : ℂ)) r :=
    Metric.closedBall_subset_closedBall hρr
  have hcompact : IsCompact K := isCompact_closedBall _ _
  have hnhds : K ∈ 𝓝 (fun j => (b j : ℂ)) := Metric.closedBall_mem_nhds _ hρ
  obtain ⟨R₀, hR₀joins, hR₀K⟩ := exists_first_leaf_seed_request (m := m) (k := k) K hnhds
  have hjoins : (D.plan R₀).working.retainedJoins = ∅ :=
    (D.pathSupply.initial_joins R₀).trans hR₀joins
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hlarger, _⟩ := (D.plan R₀).refines
  have hroom : (D.plan R₀).working.ordinary.larger ⊆ K := hlarger.trans hR₀K
  have ha : exponentCoordinates m ν (packetLastBand C) ≤
      max 0 (childBudget (exponentCoordinates m ν (packetLastBand C))) + 1 := by
    unfold childBudget
    linarith [le_max_left (exponentCoordinates m ν (packetLastBand C)) 0,
      le_max_right 0 (max (exponentCoordinates m ν (packetLastBand C)) 0 + 1)]
  have hcoefficient : K ⊆ (C.coefficient true (exponentCoordinates m ν)).domain := by
    have h := hcoeff true (exponentCoordinates m ν (packetLastBand C)) (Or.inl rfl) ha
    rw [Function.update_eq_self] at h
    exact hsub.trans h
  exact ⟨R₀, K, hjoins, hcompact, hnhds, hroom, hcoefficient,
    fun sign c hc hb => hsub.trans (hcoeff sign c hc hb),
    fun c hc sign t ht => hearlier c hc sign t (hsub ht),
    fun q l sign c hc hb => hsub.trans (hbackground q l sign c hc hb), hitems⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
