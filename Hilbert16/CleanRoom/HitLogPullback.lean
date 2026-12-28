import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.HitLogRatio
import Hilbert16.CleanRoom.HitLogRoom
import Hilbert16.CleanRoom.HitModerate
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
/-! # Transport of a center charge to the earlier chart

Read the monomial of the center at the corresponding zero-section
input on the earlier chart. Its exponent changes only by the
identification of the two flags. This also applies to an intermediate
chart before a solve where the unknown is still independent.
Source: `05-elimination.tex:233–245,283–306,319–332,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint.Earlier

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I U E : Endpoint source}
  {w : ℕ → ℝ} (h : I.Earlier U) (same : U.m = I.m)

theorem read_monomial (γ : Space U.m) (y : Space (U.n + U.k)) (hy : y ∈ U.field.core.realDomain) :
    monomialValue I.field (γ ∘ Fin.cast same.symm) (I.inputAt U h y) = monomialValue U.field γ y := by
  obtain ⟨_, read⟩ := h.current
  unfold monomialValue
  congr 2
  refine Fintype.sum_equiv (finCongr same.symm) _ _ fun i => ?_
  have eq := read y hy (Fin.cast same.symm i)
  rw [Fin.cast_cast, Fin.cast_eq_self] at eq
  exact congrArg (γ (Fin.cast same.symm i) * ·) eq

theorem pull_moderate (last : U.Earlier E)
    {γ : Space U.m} (moderate : Factors.moderate γ
      (fun a => U.field.scale (U.inputAt E last (E.anchors.point a))) w) :
    Factors.moderate (γ ∘ Fin.cast same.symm)
      (fun a => I.field.scale (I.inputAt E (h.trans last) (E.anchors.point a))) w := by
  obtain ⟨N, both⟩ := moderate
  refine ⟨N, ?_⟩
  filter_upwards [both] with i hi
  let z := I.inputAt E (h.trans last) (E.anchors.point i)
  change w i ^ N ≤ monomialValue I.field (γ ∘ Fin.cast same.symm) z ∧
    w i ^ N ≤ (monomialValue I.field (γ ∘ Fin.cast same.symm) z)⁻¹
  unfold z
  rw [Endpoint.inputAt_trans h last, Function.comp_apply,
    h.read_monomial same γ _ (last.inside _ (E.anchors.admissible i))]
  exact hi

theorem section_ratio (last : U.Earlier E)
    (jets : ∀ X : Endpoint source, NearBackgroundJets X.field X.anchors.point)
    (lim : Tendsto w atTop (𝓝 0)) (pos : ∀ᶠ i in atTop, 0 < w i)
    {γ : Space U.m} (moderate : Factors.moderate γ
      (fun t => U.field.scale (U.inputAt E last (E.anchors.point t))) w)
    {s : ℕ → ℕ} (ht : Tendsto s atTop atTop)
    {x : ℕ → Space (I.n + I.k)} {c : ℝ} (hc : 0 < c)
    (close : ∀ᶠ i in atTop, x i ∈ (h.trans last).ordinaryBall w c (s i)) :
    Tendsto (fun i => monomialValue U.field γ (U.inputAt E last (E.anchors.point (s i))) /
      monomialValue I.field (γ ∘ Fin.cast same.symm) (x i)) atTop (𝓝 1) := by
  have move := (h.trans last).monomial_ratio jets lim pos (h.pull_moderate same last moderate)
    ht hc close
  refine move.congr fun i => ?_
  rw [Endpoint.inputAt_trans h last, Function.comp_apply,
    h.read_monomial same γ _ (last.inside _ (E.anchors.admissible _))]

#print axioms read_monomial
#print axioms pull_moderate
#print axioms section_ratio

end Hilbert16.CleanRoom.Endpoint.Earlier
