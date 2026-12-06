module

public import Oqp35Ame.Ame13_26Core

/-!
# Orbit Certificate Types and Batch Checker for `AME(13, 26)`
-/

@[expose] public section

namespace Oqp35Ame.Ame13_26Cert

open Oqp35Ame.Ame13_26

structure OrbitCert where
  A : List Nat
  T : List Nat
  L : List (List Nat)
  h : List Nat
  deriving Repr

def checkBatch (bs : List OrbitCert) : Bool :=
  bs.all fun c => checkOrbitCert c.A c.T c.L c.h

theorem checkBatch_append (bs1 bs2 : List OrbitCert) :
    checkBatch (bs1 ++ bs2) = (checkBatch bs1 && checkBatch bs2) := by
  unfold checkBatch
  exact List.all_append

end Oqp35Ame.Ame13_26Cert
