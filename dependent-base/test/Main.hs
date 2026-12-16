module Main (main) where

import DependentClient (checkDependentSuite, checkProdUnitLDefinedness)
import OrderLawsClient (checkOrderLaws)
import OrdinaryInteropClient (checkOrdinaryInterop)

main :: IO ()
main = do
    interopOk <- checkOrdinaryInterop
    orderLawsOk <- checkOrderLaws
    if interopOk && orderLawsOk && checkDependentSuite
        then pure ()
        else fail "dependent-base test suite failed"
    prodUnitLOk <- checkProdUnitLDefinedness
    if prodUnitLOk
        then pure ()
        else fail "prodUnitLIso definedness check failed"
