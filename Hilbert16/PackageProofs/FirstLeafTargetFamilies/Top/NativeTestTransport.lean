import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ExactPrefixFar
/-!
# Exact selected tests and evaluations

Exact recorded histories preserve the whole evaluation, and heterogeneous
identifications of tests preserve the geometric rooms and scalar readings.
Source: 03-separation.tex:78–112,1211–1287.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

theorem leaf_exact_prefix_evaluation {R : PacketRequest m n k b} {p : Fin m} {ell : Space m}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (exact : S.Exact) (M : SelectedCoupledPrefix D.pathSupply p ell) (q : ℕ)
    (history : M.history = S.history q) : HEq (M.evaluation ()) (S.evaluation q) := by
  obtain ⟨bounds, hstate⟩ := exact q
  change HEq ((D.availability.state M.history).evaluation ()) (S.evaluation q)
  rw [history, hstate]
  rfl

theorem leaf_test_room_of_heq {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (hR : R = R') (hT : HEq T T') (sign : Bool) (j : Fin m) :
    T.geometry.room sign j = T'.geometry.room sign j := by
  cases hR
  cases eq_of_heq hT
  rfl

theorem leaf_test_epsilon_of_heq {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (hR : R = R') (hT : HEq T T') : T.geometry.epsilon = T'.geometry.epsilon := by
  cases hR
  cases eq_of_heq hT
  rfl

theorem leaf_scalar_isolation_of_heq {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (E : PacketEvaluation C T) (E' : PacketEvaluation C T')
    (hR : R = R') (hT : HEq T T') (hE : HEq E E')
    (p : Fin m) (ell : Space m) (a K c : ℝ) (H : RateThreshold m)
    (bound : ∀ sign z, z ∈ (T'.geometry.room sign p).collar →
      T'.workingAnchor ≤ z.re → H.Ready T'.path z.re →
      ‖Complex.exp ((a : ℂ) * (T'.geometry.determination sign p).scale p z) *
          (E'.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z -
        (E'.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z‖ ≤
        K * Real.exp (-c * T'.path.joinCost p z.re)) :
    ∀ sign z, z ∈ (T.geometry.room sign p).collar →
      T.workingAnchor ≤ z.re → H.Ready T.path z.re →
      ‖Complex.exp ((a : ℂ) * (T.geometry.determination sign p).scale p z) *
          (E.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z -
        (E.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z‖ ≤
        K * Real.exp (-c * T.path.joinCost p z.re) := by
  cases hR
  cases eq_of_heq hT
  cases eq_of_heq hE
  exact bound

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
