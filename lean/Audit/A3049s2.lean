import Mathlib

set_option autoImplicit false

namespace Audit.A3049s2

structure TensorPairCylinderTwist where
  Ob : Type
  HomB : Ob → Ob → Type
  HomA : Ob → Ob → Type
  idB : ∀ M : Ob, HomB M M
  idA : ∀ M : Ob, HomA M M
  compB : ∀ {M N P : Ob}, HomB M N → HomB N P → HomB M P
  compA : ∀ {M N P : Ob}, HomA M N → HomA N P → HomA M P
  unitObj : Ob
  starObj : Ob → Ob → Ob
  incl : ∀ {M N : Ob}, HomA M N → HomB M N
  incl_id : ∀ M : Ob, incl (idA M) = idB M
  incl_comp : ∀ {M N P : Ob} (f : HomA M N) (g : HomA N P),
    incl (compA f g) = compB (incl f) (incl g)
  starHom : ∀ {M M' N N' : Ob}, HomB M M' → HomA N N' → HomB (starObj M N) (starObj M' N')
  tensorHomA : ∀ {M M' N N' : Ob}, HomA M M' → HomA N N' → HomA (starObj M N) (starObj M' N')
  starHom_incl : ∀ {M M' N N' : Ob} (f : HomA M M') (g : HomA N N'),
    incl (tensorHomA f g) = starHom (incl f) g
  alphaB : ∀ M N N' : Ob, HomB (starObj (starObj M N) N') (starObj M (starObj N N'))
  rhoB : ∀ M : Ob, HomB (starObj M unitObj) M
  alphaA : ∀ M N N' : Ob, HomA (starObj (starObj M N) N') (starObj M (starObj N N'))
  rhoA : ∀ M : Ob, HomA (starObj M unitObj) M
  alpha_restrict : ∀ M N N' : Ob, incl (alphaA M N N') = alphaB M N N'
  rho_restrict : ∀ M : Ob, incl (rhoA M) = rhoB M
  braiding : ∀ M N : Ob, HomA (starObj M N) (starObj N M)
  t : ∀ M : Ob, HomB M M
  t_inv : ∀ M : Ob, HomB M M
  t_inv_left : ∀ M : Ob, compB (t M) (t_inv M) = idB M
  t_inv_right : ∀ M : Ob, compB (t_inv M) (t M) = idB M
  t_natural : ∀ {M N : Ob} (f : HomA M N), compB (incl f) (t N) = compB (t M) (incl f)
  t_fusion : ∀ M N : Ob, t (starObj M N) =
    compB (compB (compB (incl (braiding M N)) (starHom (t N) (idA M)))
      (incl (braiding N M))) (starHom (t M) (idA N))

def claim_1 : Prop :=
  ∀ (D : TensorPairCylinderTwist) (M N : D.Ob),
    D.compB (D.compB (D.compB (D.incl (D.braiding M N)) (D.starHom (D.t N) (D.idA M)))
      (D.incl (D.braiding N M))) (D.starHom (D.t M) (D.idA N)) =
    D.compB (D.compB (D.compB (D.starHom (D.t M) (D.idA N)) (D.incl (D.braiding M N)))
      (D.starHom (D.t N) (D.idA M))) (D.incl (D.braiding N M))

end Audit.A3049s2
