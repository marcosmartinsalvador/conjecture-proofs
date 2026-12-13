import conjectures.oberwolfach_three.Cover
import conjectures.oberwolfach_three.Seeds0
import conjectures.oberwolfach_three.Seeds1
import conjectures.oberwolfach_three.Seeds2
import conjectures.oberwolfach_three.Seeds3

namespace Ober
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem base109_3 : Row 109 3 3 := by
  refine rowCons (realize seed1422 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1423 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1424 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1425 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1426 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1427 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1428 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1429 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1422 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1430 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1431 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1432 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1433 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1427 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1428 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1434 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1422 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1430 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1431 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1432 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1433 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1427 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1428 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1434 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1422 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1430 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1431 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1432 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1433 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1427 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1428 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1434 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1435 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1430 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1431 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1432 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1433 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1436 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1428 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1434 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1435 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1430 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1431 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1432 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1433 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1436 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1428 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1434 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1435 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1430 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1431 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base109_4 : Row 109 4 4 := by
  refine rowCons (realize seed1437 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1438 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1439 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1440 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1441 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1442 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1443 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1444 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1445 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1446 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1439 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1447 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1441 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1448 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1443 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1444 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1445 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1446 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1439 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1447 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1441 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1448 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1443 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1444 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1445 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1446 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1439 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1447 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1441 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1448 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1443 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1444 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1445 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1446 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1449 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1447 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1441 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1448 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1450 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1444 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1445 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1446 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1449 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1447 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1441 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1448 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1450 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1444 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1445 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base109_5 : Row 109 5 5 := by
  refine rowCons (realize seed1451 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1452 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1453 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1454 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1455 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1456 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1457 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1458 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1451 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1452 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1453 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1454 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1455 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1456 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1457 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1458 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1451 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1452 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1453 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1454 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1455 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1456 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1457 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1458 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1451 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1452 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1453 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1454 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1455 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1456 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1457 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1458 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1459 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1452 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1460 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1454 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1455 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1461 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1462 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1458 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1459 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1452 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1460 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1454 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1455 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1461 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1462 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1458 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base109_6 : Row 109 6 6 := by
  refine rowCons (realize seed1463 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1464 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1465 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1466 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1467 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1468 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1469 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1470 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1463 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1471 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1465 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1466 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1467 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1468 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1469 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1470 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1463 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1471 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1465 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1466 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1467 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1468 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1469 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1470 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1463 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1471 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1465 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1466 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1467 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1468 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1469 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1470 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1472 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1471 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1465 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1473 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1467 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1468 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1474 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1475 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1472 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1471 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1465 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1473 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1467 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1468 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base109_7 : Row 109 7 7 := by
  refine rowCons (realize seed1476 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1477 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1478 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1479 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1480 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1481 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1482 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1483 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1476 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1477 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1478 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1479 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1480 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1481 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1482 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1483 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1476 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1477 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1478 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1479 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1480 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1481 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1482 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1483 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1476 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1477 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1478 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1479 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1480 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1481 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1484 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1483 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1485 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1477 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1486 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1479 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1480 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1481 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1484 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1483 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1487 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1477 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1486 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1479 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1480 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base109_8 : Row 109 8 8 := by
  refine rowCons (realize seed1488 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1489 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1490 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1491 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1492 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1493 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1494 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1495 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1496 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1489 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1490 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1491 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1492 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1493 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1494 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1495 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1496 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1489 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1490 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1491 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1492 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1493 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1494 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1495 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1496 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1489 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1490 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1497 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1492 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1493 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1494 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1495 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1496 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1489 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1498 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1497 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1499 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1493 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1500 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1495 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1501 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1489 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1498 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base109_9 : Row 109 9 9 := by
  refine rowCons (realize seed1502 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1503 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1504 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1505 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1506 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1507 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1508 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1509 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1502 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1503 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1510 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1505 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1506 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1507 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1508 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1509 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1502 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1503 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1510 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1505 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1506 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1507 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1508 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1509 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1502 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1503 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1510 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1505 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1506 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1511 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1508 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1509 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1512 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1513 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1510 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1505 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1514 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1511 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1508 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1509 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1515 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1516 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base109_10 : Row 109 10 10 := by
  refine rowCons (realize seed1517 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1518 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1519 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1520 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1521 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1522 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1523 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1524 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1517 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1518 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1519 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1520 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1521 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1522 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1523 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1524 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1517 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1518 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1519 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1520 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1521 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1522 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1523 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1524 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1517 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1518 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1519 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1525 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1521 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1522 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1523 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1524 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1517 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1526 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1527 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1525 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1528 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1529 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1523 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1524 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base109_11 : Row 109 11 11 := by
  refine rowCons (realize seed1422 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1530 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1531 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1532 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1533 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1427 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1534 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1535 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1422 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1530 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1531 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1532 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1533 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1427 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1534 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1535 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1422 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1530 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1531 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1532 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1533 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1427 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1534 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1535 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1536 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1530 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1531 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1537 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1533 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1538 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1534 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1535 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1536 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1539 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1531 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1537 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1540 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1538 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1534 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base109_12 : Row 109 12 12 := by
  refine rowCons (realize seed1541 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1542 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1439 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1543 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1544 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1545 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1443 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1546 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1541 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1542 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1439 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1543 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1544 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1545 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1443 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1546 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1541 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1542 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1439 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1543 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1544 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1545 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1443 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1546 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1541 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1547 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1548 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1543 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1549 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1545 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1550 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1551 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1552 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1547 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1553 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1554 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1549 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base109_13 : Row 109 13 13 := by
  refine rowCons (realize seed1451 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1555 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1453 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1556 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1557 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1456 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1457 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1558 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1451 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1555 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1453 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1556 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1557 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1456 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1457 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1558 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1451 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1555 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1453 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1556 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1557 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1456 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1457 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1558 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1559 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1555 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1560 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1556 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1561 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1562 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1563 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1564 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1559 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1565 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1566 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1567 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base109_14 : Row 109 14 14 := by
  refine rowCons (realize seed1463 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1568 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1569 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1466 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1570 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1571 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1469 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1470 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1463 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1568 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1569 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1466 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1572 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1571 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1469 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1470 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1463 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1573 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1569 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1466 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1572 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1571 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1469 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1470 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1574 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1573 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1569 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1575 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1572 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1576 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1577 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1578 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1574 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1573 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base109_15 : Row 109 15 15 := by
  refine rowCons (realize seed1476 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1579 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1478 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1580 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1581 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1582 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1482 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1583 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1476 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1579 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1478 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1580 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1581 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1582 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1482 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1583 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1476 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1579 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1478 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1580 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1581 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1582 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1584 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1583 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1485 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1579 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1585 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1586 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1587 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1582 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1588 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1583 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1589 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base109_16 : Row 109 16 16 := by
  refine rowCons (realize seed1496 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1590 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1490 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1491 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1492 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1591 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1494 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1592 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1496 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1590 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1490 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1491 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1492 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1593 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1494 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1592 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1496 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1590 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1490 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1594 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1492 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1593 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1494 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1592 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1496 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1590 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1595 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1594 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1596 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1593 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1597 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base109_17 : Row 109 17 17 := by
  refine rowCons (realize seed1502 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1503 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1598 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1599 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1506 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1507 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1600 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1601 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1502 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1503 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1598 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1599 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1506 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1507 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1600 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1601 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1502 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1503 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1598 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1599 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1506 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1511 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1600 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1601 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1512 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1513 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1598 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1599 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1602 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1511 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base109_18 : Row 109 18 18 := by
  refine rowCons (realize seed1603 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1518 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1519 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1520 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1521 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1522 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1604 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1605 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1603 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1518 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1519 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1520 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1521 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1522 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1604 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1605 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1603 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1518 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1519 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1606 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1521 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1522 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1607 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1608 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1609 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1526 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1610 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1611 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base109_19 : Row 109 19 19 := by
  refine rowCons (realize seed1422 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1530 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1612 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1532 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1533 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1427 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1613 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1614 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1422 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1530 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1612 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1532 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1533 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1427 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1613 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1614 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1615 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1530 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1612 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1616 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1533 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1617 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1613 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1614 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1615 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1539 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1612 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base109_20 : Row 109 20 20 := by
  refine rowCons (realize seed1541 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1542 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1439 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1543 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1544 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1618 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1443 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1546 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1541 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1542 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1439 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1543 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1544 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1618 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1443 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1546 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1541 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1619 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1548 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1543 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1620 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1618 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1550 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1551 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1552 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base109_21 : Row 109 21 21 := by
  refine rowCons (realize seed1451 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1555 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1453 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1556 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1557 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1456 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1457 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1558 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1451 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1555 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1453 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1556 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1557 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1456 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1457 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1558 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1621 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1555 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1560 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1556 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1561 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1562 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1563 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1564 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base109_22 : Row 109 22 22 := by
  refine rowCons (realize seed1463 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1568 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1569 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1466 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1572 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1571 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1469 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1470 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1463 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1573 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1569 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1466 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1572 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1571 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1469 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1470 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1574 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1573 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1569 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1575 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1572 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1576 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base109_23 : Row 109 23 23 := by
  refine rowCons (realize seed1476 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1579 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1478 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1580 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1581 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1582 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1482 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1583 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1476 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1579 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1478 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1580 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1581 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1582 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1584 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1583 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1485 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1579 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1622 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1586 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1587 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base109_24 : Row 109 24 24 := by
  refine rowCons (realize seed1496 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1590 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1490 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1491 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1492 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1593 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1494 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1592 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1496 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1590 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1490 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1594 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1492 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1593 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1494 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1592 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1496 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1590 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1595 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base109_25 : Row 109 25 25 := by
  refine rowCons (realize seed1502 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1503 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1598 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1599 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1506 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1507 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1600 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1601 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1502 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1503 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1598 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1599 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1506 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1511 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1600 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1601 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1512 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1513 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base109_26 : Row 109 26 26 := by
  refine rowCons (realize seed1603 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1518 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1519 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1520 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1521 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1522 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1604 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1605 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1603 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1518 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1519 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1606 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1521 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1522 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1607 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1608 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base109_27 : Row 109 27 27 := by
  refine rowCons (realize seed1422 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1530 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1612 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1532 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1533 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1427 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1613 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1614 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1615 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1530 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1612 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1616 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1533 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1617 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1613 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base109_28 : Row 109 28 28 := by
  refine rowCons (realize seed1541 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1542 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1439 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1543 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1544 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1618 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1443 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1546 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1541 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1619 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1548 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1543 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1620 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base109_29 : Row 109 29 29 := by
  refine rowCons (realize seed1451 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1555 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1453 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1556 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1557 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1456 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1457 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1558 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1621 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1555 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1560 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1556 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base109_30 : Row 109 30 30 := by
  refine rowCons (realize seed1463 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1573 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1569 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1466 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1572 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1571 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1469 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1470 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1574 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1573 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base109_31 : Row 109 31 31 := by
  refine rowCons (realize seed1476 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1579 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1478 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1580 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1581 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1582 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1584 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1583 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1485 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base109_32 : Row 109 32 32 := by
  refine rowCons (realize seed1496 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1590 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1490 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1594 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1492 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1593 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1494 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base109_33 : Row 109 33 33 := by
  refine rowCons (realize seed1502 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1503 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1598 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1599 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1506 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1511 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base109_34 : Row 109 34 34 := by
  refine rowCons (realize seed1603 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1518 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1519 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1606 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base109_35 : Row 109 35 35 := by
  refine rowCons (realize seed1615 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1530 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1612 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base109_36 : Row 109 36 36 := by
  refine rowCons (realize seed1541 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem tri109 : Tri 109 3 := by
  refine triCons base109_3 ?_
  refine triCons base109_4 ?_
  refine triCons base109_5 ?_
  refine triCons base109_6 ?_
  refine triCons base109_7 ?_
  refine triCons base109_8 ?_
  refine triCons base109_9 ?_
  refine triCons base109_10 ?_
  refine triCons base109_11 ?_
  refine triCons base109_12 ?_
  refine triCons base109_13 ?_
  refine triCons base109_14 ?_
  refine triCons base109_15 ?_
  refine triCons base109_16 ?_
  refine triCons base109_17 ?_
  refine triCons base109_18 ?_
  refine triCons base109_19 ?_
  refine triCons base109_20 ?_
  refine triCons base109_21 ?_
  refine triCons base109_22 ?_
  refine triCons base109_23 ?_
  refine triCons base109_24 ?_
  refine triCons base109_25 ?_
  refine triCons base109_26 ?_
  refine triCons base109_27 ?_
  refine triCons base109_28 ?_
  refine triCons base109_29 ?_
  refine triCons base109_30 ?_
  refine triCons base109_31 ?_
  refine triCons base109_32 ?_
  refine triCons base109_33 ?_
  refine triCons base109_34 ?_
  refine triCons base109_35 ?_
  refine triCons base109_36 ?_
  exact endTri (by decide)

theorem base110_3 : Row 110 3 3 := by
  refine rowCons (realize seed1623 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1624 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1625 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1626 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1627 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1628 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1629 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1630 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1623 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1624 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1625 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1626 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1627 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1628 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1629 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1630 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1623 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1624 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1625 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1626 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1627 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1628 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1629 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1630 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1623 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1624 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1625 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1626 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1627 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1628 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1629 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1630 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1631 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1632 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1633 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1634 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1635 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1628 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1629 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1636 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1631 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1632 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1633 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1634 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1635 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1628 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1629 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1636 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1631 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1632 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1633 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base110_4 : Row 110 4 4 := by
  refine rowCons (realize seed1637 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1638 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1639 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1640 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1641 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1642 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1643 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1644 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1645 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1638 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1639 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1640 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1641 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1642 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1643 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1644 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1645 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1638 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1639 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1640 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1641 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1642 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1643 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1644 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1645 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1638 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1639 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1640 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1641 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1642 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1643 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1646 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1645 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1647 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1648 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1649 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1641 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1642 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1643 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1646 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1650 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1647 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1648 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1649 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1641 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1642 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1643 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1646 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1650 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1647 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base110_5 : Row 110 5 5 := by
  refine rowCons (realize seed1651 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1652 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1653 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1654 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1655 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1656 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1657 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1658 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1651 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1652 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1653 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1654 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1655 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1656 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1657 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1658 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1651 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1652 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1653 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1654 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1655 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1656 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1657 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1658 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1651 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1652 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1653 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1654 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1655 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1656 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1657 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1659 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1660 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1661 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1662 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1654 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1663 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1656 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1657 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1659 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1660 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1661 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1662 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1654 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1663 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1656 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1657 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1664 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base110_6 : Row 110 6 6 := by
  refine rowCons (realize seed1665 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1666 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1667 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1668 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1669 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1670 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1671 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1672 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1665 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1666 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1667 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1668 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1669 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1670 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1671 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1672 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1665 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1666 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1667 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1668 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1669 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1670 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1671 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1672 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1665 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1666 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1667 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1668 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1669 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1670 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1673 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1672 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1674 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1675 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1667 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1668 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1669 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1670 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1673 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1676 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1674 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1675 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1667 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1668 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1669 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1670 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1673 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base110_7 : Row 110 7 7 := by
  refine rowCons (realize seed1677 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1678 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1679 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1680 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1681 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1682 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1683 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1684 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1677 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1678 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1679 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1680 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1681 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1682 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1683 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1684 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1677 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1678 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1679 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1680 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1681 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1682 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1683 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1684 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1677 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1678 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1679 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1680 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1681 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1682 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1683 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1685 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1686 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1687 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1688 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1689 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1690 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1682 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1683 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1685 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1686 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1687 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1691 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1689 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1690 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base110_8 : Row 110 8 8 := by
  refine rowCons (realize seed1692 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1693 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1694 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1695 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1696 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1697 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1698 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1699 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1692 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1693 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1694 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1695 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1696 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1697 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1698 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1699 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1692 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1693 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1694 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1695 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1696 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1697 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1698 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1699 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1692 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1693 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1694 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1700 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1696 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1697 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1698 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1699 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1701 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1693 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1702 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1700 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1703 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1704 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1705 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1706 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1701 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1693 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1702 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1700 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base110_9 : Row 110 9 9 := by
  refine rowCons (realize seed1707 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1708 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1709 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1710 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1711 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1712 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1713 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1714 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1707 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1708 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1709 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1710 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1711 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1712 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1713 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1714 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1707 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1708 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1709 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1710 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1711 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1712 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1713 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1714 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1707 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1708 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1709 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1710 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1715 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1712 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1713 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1714 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1716 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1708 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1717 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1718 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1715 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1712 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1719 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1720 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1716 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1708 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base110_10 : Row 110 10 10 := by
  refine rowCons (realize seed1721 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1722 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1723 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1724 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1725 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1726 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1727 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1728 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1721 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1729 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1730 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1724 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1725 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1726 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1727 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1728 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1721 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1729 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1730 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1724 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1725 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1726 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1727 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1728 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1721 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1729 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1730 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1724 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1725 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1731 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1727 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1728 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1721 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1729 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1730 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1732 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1733 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1731 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1734 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1728 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1721 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base110_11 : Row 110 11 11 := by
  refine rowCons (realize seed1623 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1624 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1735 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1626 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1736 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1737 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1738 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1630 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1623 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1624 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1735 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1626 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1736 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1737 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1738 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1630 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1623 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1624 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1735 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1626 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1736 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1737 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1738 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1630 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1739 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1740 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1735 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1741 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1736 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1742 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1743 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1744 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1739 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1740 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1745 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1741 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1746 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1742 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1743 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base110_12 : Row 110 12 12 := by
  refine rowCons (realize seed1645 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1638 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1639 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1747 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1748 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1749 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1750 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1644 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1645 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1638 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1639 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1747 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1748 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1749 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1750 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1644 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1645 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1638 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1639 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1747 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1748 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1749 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1750 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1751 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1645 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1752 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1753 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1747 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1748 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1749 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1754 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1755 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1756 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1752 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1753 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1757 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1758 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1759 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base110_13 : Row 110 13 13 := by
  refine rowCons (realize seed1651 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1652 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1653 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1760 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1655 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1761 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1762 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1658 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1651 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1652 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1653 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1760 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1655 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1761 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1763 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1658 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1651 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1652 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1653 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1760 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1655 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1761 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1763 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1659 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1764 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1765 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1766 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1760 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1767 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1761 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1763 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1659 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1768 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1769 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1770 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1771 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base110_14 : Row 110 14 14 := by
  refine rowCons (realize seed1665 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1666 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1772 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1773 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1774 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1775 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1671 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1672 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1665 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1666 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1772 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1773 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1774 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1775 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1671 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1672 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1665 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1666 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1772 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1773 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1774 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1775 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1673 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1672 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1674 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1776 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1777 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1778 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1774 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1775 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1673 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1676 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1674 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1776 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1777 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base110_15 : Row 110 15 15 := by
  refine rowCons (realize seed1677 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1678 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1679 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1680 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1681 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1779 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1780 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1684 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1677 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1678 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1679 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1680 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1681 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1779 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1780 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1684 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1677 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1678 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1679 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1680 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1681 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1779 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1780 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1781 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1782 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1783 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1688 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1784 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1785 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1779 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1786 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1781 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1787 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base110_16 : Row 110 16 16 := by
  refine rowCons (realize seed1692 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1788 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1694 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1695 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1696 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1697 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1698 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1699 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1692 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1789 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1694 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1695 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1696 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1697 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1698 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1699 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1692 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1789 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1694 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1790 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1696 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1697 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1698 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1699 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1791 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1789 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1702 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1790 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1703 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1704 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1792 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1706 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base110_17 : Row 110 17 17 := by
  refine rowCons (realize seed1707 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1793 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1709 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1710 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1711 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1794 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1713 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1714 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1707 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1793 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1709 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1710 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1711 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1794 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1713 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1714 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1707 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1793 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1709 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1710 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1795 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1794 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1713 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1714 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1796 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1793 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1797 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1798 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1795 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1794 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base110_18 : Row 110 18 18 := by
  refine rowCons (realize seed1799 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1729 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1730 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1724 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1725 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1726 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1727 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1800 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1799 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1729 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1730 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1724 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1725 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1726 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1727 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1800 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1799 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1729 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1730 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1724 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1725 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1731 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1727 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1800 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1799 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1729 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1730 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1732 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1733 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base110_19 : Row 110 19 19 := by
  refine rowCons (realize seed1623 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1624 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1735 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1626 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1736 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1737 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1738 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1630 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1623 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1624 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1735 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1626 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1736 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1737 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1738 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1630 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1739 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1740 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1735 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1741 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1736 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1801 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1743 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1802 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1739 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1740 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1745 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base110_20 : Row 110 20 20 := by
  refine rowCons (realize seed1645 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1638 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1639 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1747 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1748 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1749 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1750 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1644 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1645 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1638 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1639 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1747 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1748 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1749 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1750 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1751 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1645 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1803 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1804 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1747 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1748 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1749 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1805 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1806 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1756 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1803 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base110_21 : Row 110 21 21 := by
  refine rowCons (realize seed1651 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1652 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1653 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1760 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1655 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1761 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1763 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1658 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1651 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1652 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1653 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1760 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1655 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1761 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1763 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1659 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1764 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1765 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1766 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1760 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1767 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1761 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1763 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1659 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base110_22 : Row 110 22 22 := by
  refine rowCons (realize seed1665 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1666 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1772 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1773 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1774 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1775 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1671 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1672 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1665 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1666 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1772 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1773 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1774 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1775 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1673 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1672 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1674 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1776 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1777 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1778 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1774 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1775 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1673 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base110_23 : Row 110 23 23 := by
  refine rowCons (realize seed1677 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1678 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1679 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1680 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1681 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1779 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1780 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1684 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1677 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1678 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1679 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1680 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1681 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1779 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1780 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1781 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1782 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1783 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1688 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1784 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1785 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base110_24 : Row 110 24 24 := by
  refine rowCons (realize seed1692 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1789 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1694 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1695 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1696 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1697 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1698 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1699 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1692 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1789 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1694 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1790 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1696 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1697 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1698 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1699 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1791 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1789 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1702 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1790 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base110_25 : Row 110 25 25 := by
  refine rowCons (realize seed1707 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1793 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1709 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1710 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1711 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1794 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1713 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1714 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1707 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1793 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1709 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1710 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1795 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1794 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1713 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1714 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1796 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1793 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base110_26 : Row 110 26 26 := by
  refine rowCons (realize seed1799 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1729 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1730 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1724 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1725 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1726 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1727 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1800 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1799 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1729 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1730 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1724 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1725 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1731 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1727 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1800 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1799 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base110_27 : Row 110 27 27 := by
  refine rowCons (realize seed1623 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1624 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1735 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1626 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1736 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1737 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1738 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1630 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1739 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1740 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1735 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1741 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1736 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1801 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1743 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base110_28 : Row 110 28 28 := by
  refine rowCons (realize seed1645 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1638 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1639 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1747 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1748 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1749 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1750 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1751 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1645 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1803 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1804 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1747 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1748 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1749 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base110_29 : Row 110 29 29 := by
  refine rowCons (realize seed1651 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1652 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1653 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1760 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1655 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1761 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1763 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1659 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1764 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1765 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1766 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1760 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base110_30 : Row 110 30 30 := by
  refine rowCons (realize seed1665 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1666 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1772 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1773 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1774 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1775 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1673 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1672 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1674 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1776 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1777 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base110_31 : Row 110 31 31 := by
  refine rowCons (realize seed1677 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1678 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1679 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1680 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1681 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1779 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1780 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1781 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1782 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base110_32 : Row 110 32 32 := by
  refine rowCons (realize seed1692 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1789 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1694 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1790 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1696 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1697 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1698 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1699 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base110_33 : Row 110 33 33 := by
  refine rowCons (realize seed1707 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1793 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1709 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1710 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1795 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1794 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base110_34 : Row 110 34 34 := by
  refine rowCons (realize seed1799 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1729 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1730 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1724 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1725 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base110_35 : Row 110 35 35 := by
  refine rowCons (realize seed1739 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1807 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1745 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base110_36 : Row 110 36 36 := by
  refine rowCons (realize seed1808 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1803 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem tri110 : Tri 110 3 := by
  refine triCons base110_3 ?_
  refine triCons base110_4 ?_
  refine triCons base110_5 ?_
  refine triCons base110_6 ?_
  refine triCons base110_7 ?_
  refine triCons base110_8 ?_
  refine triCons base110_9 ?_
  refine triCons base110_10 ?_
  refine triCons base110_11 ?_
  refine triCons base110_12 ?_
  refine triCons base110_13 ?_
  refine triCons base110_14 ?_
  refine triCons base110_15 ?_
  refine triCons base110_16 ?_
  refine triCons base110_17 ?_
  refine triCons base110_18 ?_
  refine triCons base110_19 ?_
  refine triCons base110_20 ?_
  refine triCons base110_21 ?_
  refine triCons base110_22 ?_
  refine triCons base110_23 ?_
  refine triCons base110_24 ?_
  refine triCons base110_25 ?_
  refine triCons base110_26 ?_
  refine triCons base110_27 ?_
  refine triCons base110_28 ?_
  refine triCons base110_29 ?_
  refine triCons base110_30 ?_
  refine triCons base110_31 ?_
  refine triCons base110_32 ?_
  refine triCons base110_33 ?_
  refine triCons base110_34 ?_
  refine triCons base110_35 ?_
  refine triCons base110_36 ?_
  exact endTri (by decide)

theorem base111_3 : Row 111 3 3 := by
  refine rowCons (realize seed1809 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1810 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1811 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1812 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1813 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1814 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1815 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1816 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1817 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1818 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1811 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1812 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1819 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1814 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1815 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1816 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1817 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1818 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1811 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1812 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1819 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1814 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1815 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1816 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1817 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1818 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1811 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1812 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1819 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1814 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1815 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1816 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1817 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1818 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1820 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1812 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1819 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1814 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1815 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1816 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1817 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1818 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1820 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1812 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1821 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1814 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1815 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1816 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1817 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1818 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1820 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1812 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base111_4 : Row 111 4 4 := by
  refine rowCons (realize seed1822 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1823 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1824 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1825 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1826 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1827 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1828 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1829 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1830 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1823 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1831 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1832 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1826 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1827 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1828 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1829 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1830 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1823 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1831 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1832 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1826 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1827 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1828 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1829 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1830 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1823 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1831 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1832 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1826 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1827 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1828 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1829 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1830 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1833 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1831 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1832 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1826 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1834 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1828 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1829 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1835 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1836 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1831 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1832 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1826 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1834 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1828 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1829 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1835 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1837 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base111_5 : Row 111 5 5 := by
  refine rowCons (realize seed1838 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1839 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1840 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1841 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1842 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1843 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1844 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1845 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1846 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1847 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1840 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1841 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1842 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1843 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1844 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1845 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1846 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1847 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1840 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1841 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1842 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1843 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1844 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1845 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1846 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1847 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1840 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1841 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1842 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1843 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1848 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1849 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1846 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1847 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1850 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1841 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1851 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1843 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1848 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1849 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1852 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1847 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1850 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1841 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1851 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1843 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1848 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1849 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1852 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base111_6 : Row 111 6 6 := by
  refine rowCons (realize seed1853 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1854 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1855 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1856 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1857 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1858 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1859 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1860 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1853 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1854 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1855 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1856 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1857 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1858 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1859 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1860 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1853 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1854 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1855 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1856 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1857 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1858 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1859 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1860 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1853 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1854 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1855 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1856 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1857 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1861 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1859 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1860 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1862 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1863 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1864 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1865 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1866 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1861 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1859 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1867 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1862 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1863 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1864 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1865 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1866 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1861 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1859 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base111_7 : Row 111 7 7 := by
  refine rowCons (realize seed1868 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1869 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1870 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1871 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1872 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1873 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1874 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1875 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1868 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1869 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1870 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1871 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1872 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1873 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1874 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1875 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1868 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1869 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1870 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1871 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1872 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1873 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1874 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1875 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1868 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1869 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1870 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1871 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1872 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1873 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1874 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1876 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1877 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1878 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1879 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1880 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1872 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1873 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1881 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1876 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1877 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1878 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1879 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1880 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1872 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1873 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base111_8 : Row 111 8 8 := by
  refine rowCons (realize seed1882 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1883 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1884 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1885 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1886 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1887 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1888 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1889 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1882 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1883 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1884 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1885 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1886 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1887 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1888 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1889 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1882 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1883 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1884 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1885 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1886 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1887 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1888 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1889 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1882 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1883 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1884 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1885 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1890 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1887 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1891 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1892 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1893 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1894 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1884 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1895 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1890 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1887 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1891 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1892 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1893 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1894 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1884 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1896 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base111_9 : Row 111 9 9 := by
  refine rowCons (realize seed1897 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1898 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1899 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1900 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1901 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1902 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1903 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1904 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1897 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1905 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1899 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1900 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1901 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1902 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1903 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1904 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1897 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1905 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1899 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1900 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1901 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1902 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1903 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1904 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1897 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1905 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1899 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1906 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1907 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1908 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1909 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1910 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1911 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1905 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1899 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1906 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1907 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1908 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1909 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1912 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1913 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1905 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1899 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base111_10 : Row 111 10 10 := by
  refine rowCons (realize seed1914 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1915 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1916 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1917 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1918 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1919 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1920 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1921 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1922 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1915 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1916 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1917 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1918 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1919 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1920 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1921 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1922 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1915 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1916 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1917 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1918 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1919 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1920 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1921 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1922 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1915 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1916 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1917 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1923 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1924 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1920 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1921 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1922 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1915 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1925 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1917 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1923 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1924 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1920 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1921 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1926 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base111_11 : Row 111 11 11 := by
  refine rowCons (realize seed1927 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1928 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1811 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1929 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1819 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1930 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1931 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1932 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1927 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1928 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1811 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1929 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1819 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1930 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1931 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1932 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1927 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1928 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1811 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1929 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1819 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1930 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1931 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1932 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1927 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1928 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1933 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1934 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1819 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1930 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1935 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1932 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1936 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1937 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1938 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1934 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1939 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1930 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1935 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1940 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base111_12 : Row 111 12 12 := by
  refine rowCons (realize seed1830 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1823 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1941 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1942 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1943 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1827 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1944 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1945 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1830 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1823 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1941 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1942 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1943 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1827 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1944 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1945 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1830 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1823 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1941 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1942 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1943 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1827 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1944 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1945 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1830 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1833 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1941 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1942 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1946 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1947 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1944 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1945 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1948 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1836 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1949 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1950 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1946 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1947 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base111_13 : Row 111 13 13 := by
  refine rowCons (realize seed1846 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1951 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1840 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1952 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1842 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1953 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1844 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1845 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1846 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1951 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1840 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1954 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1842 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1955 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1844 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1845 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1846 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1951 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1840 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1954 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1842 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1955 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1956 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1957 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1846 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1958 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1959 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1954 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1960 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1955 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1961 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1957 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1962 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1958 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1963 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1954 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1960 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base111_14 : Row 111 14 14 := by
  refine rowCons (realize seed1853 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1854 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1855 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1856 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1857 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1858 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1964 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1860 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1853 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1854 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1855 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1856 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1857 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1858 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1964 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1860 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1853 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1854 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1855 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1856 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1857 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1861 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1964 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1860 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1862 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1965 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1966 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1967 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1968 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1861 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1964 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1969 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1862 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1970 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1971 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base111_15 : Row 111 15 15 := by
  refine rowCons (realize seed1868 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1869 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1870 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1871 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1972 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1973 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1874 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1875 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1868 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1869 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1870 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1871 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1972 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1973 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1874 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1875 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1868 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1869 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1870 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1871 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1972 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1973 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1874 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1974 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1975 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1976 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1977 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1978 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1972 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1973 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1979 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1980 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1981 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1976 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base111_16 : Row 111 16 16 := by
  refine rowCons (realize seed1882 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1883 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1982 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1885 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1886 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1983 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1888 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1889 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1882 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1883 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1982 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1885 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1886 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1984 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1888 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1889 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1882 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1883 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1982 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1885 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1985 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1984 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1891 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1892 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1986 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1987 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1982 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1895 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1985 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1984 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1891 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1892 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base111_17 : Row 111 17 17 := by
  refine rowCons (realize seed1897 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1988 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1989 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1900 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1901 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1902 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1903 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1904 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1897 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1988 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1989 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1900 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1901 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1902 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1903 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1904 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1897 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1988 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1989 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1990 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1991 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1908 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1992 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1910 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1911 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1988 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1993 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1990 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1991 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1908 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1992 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base111_18 : Row 111 18 18 := by
  refine rowCons (realize seed1922 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1994 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1916 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1995 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1918 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1919 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1996 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1997 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1922 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1994 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1916 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1995 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1918 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1919 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1996 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1998 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1922 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1999 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1916 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1995 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2000 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1924 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1996 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1998 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1922 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1999 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2001 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1995 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2002 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base111_19 : Row 111 19 19 := by
  refine rowCons (realize seed1927 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1928 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1811 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1929 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1819 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2003 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1931 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1932 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1927 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1928 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1811 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1929 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1819 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2003 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1931 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1932 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1927 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1928 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1933 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1934 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1819 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2003 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2004 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1932 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2005 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1937 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2006 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1934 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base111_20 : Row 111 20 20 := by
  refine rowCons (realize seed1830 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1823 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1941 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1942 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1943 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1827 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1944 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1945 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1830 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1823 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1941 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1942 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1943 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1827 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1944 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1945 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1830 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1833 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1941 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1942 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1946 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1947 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1944 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1945 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1948 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1836 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base111_21 : Row 111 21 21 := by
  refine rowCons (realize seed1846 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1951 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1840 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1954 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1842 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1955 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1844 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1845 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1846 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1951 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1840 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1954 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1842 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1955 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1956 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2007 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1846 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1958 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1959 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1954 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1960 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1955 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2008 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2007 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1962 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base111_22 : Row 111 22 22 := by
  refine rowCons (realize seed1853 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1854 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1855 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1856 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1857 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1858 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1964 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1860 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1853 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1854 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1855 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1856 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1857 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1861 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1964 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1860 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1862 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1965 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1966 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1967 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1968 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1861 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1964 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base111_23 : Row 111 23 23 := by
  refine rowCons (realize seed1868 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1869 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1870 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1871 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1972 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1973 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1874 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1875 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1868 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1869 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1870 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1871 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1972 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1973 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1874 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1974 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1975 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1976 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1977 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1978 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1972 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1973 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base111_24 : Row 111 24 24 := by
  refine rowCons (realize seed1882 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1883 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1982 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1885 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1886 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1984 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1888 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1889 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1882 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1883 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1982 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1885 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1985 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1984 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1891 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1892 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1986 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1987 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1982 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1895 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base111_25 : Row 111 25 25 := by
  refine rowCons (realize seed1897 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1988 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1989 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1900 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1901 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1902 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1903 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1904 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1897 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1988 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1989 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1990 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1991 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1908 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1992 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1910 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1911 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1988 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1993 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base111_26 : Row 111 26 26 := by
  refine rowCons (realize seed1922 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1994 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1916 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1995 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1918 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1919 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1996 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1998 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1922 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1999 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1916 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1995 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2000 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1924 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1996 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1998 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1922 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base111_27 : Row 111 27 27 := by
  refine rowCons (realize seed1927 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1928 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1811 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1929 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1819 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2003 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1931 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1932 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1927 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1928 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1933 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1934 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1819 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2003 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2004 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1932 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base111_28 : Row 111 28 28 := by
  refine rowCons (realize seed1830 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1823 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1941 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1942 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1943 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1827 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1944 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1945 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1830 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1833 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1941 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1942 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1946 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1947 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base111_29 : Row 111 29 29 := by
  refine rowCons (realize seed1846 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1951 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1840 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1954 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1842 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1955 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1956 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2007 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1846 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1958 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1959 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1954 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1960 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base111_30 : Row 111 30 30 := by
  refine rowCons (realize seed1853 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1854 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1855 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1856 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1857 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1861 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1964 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1860 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1862 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1965 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1966 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base111_31 : Row 111 31 31 := by
  refine rowCons (realize seed1868 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1869 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1870 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1871 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1972 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1973 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1874 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1974 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1975 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1976 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base111_32 : Row 111 32 32 := by
  refine rowCons (realize seed1882 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1883 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1982 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1885 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1985 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1984 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1891 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1892 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base111_33 : Row 111 33 33 := by
  refine rowCons (realize seed1897 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1988 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1989 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1990 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1991 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1908 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1992 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base111_34 : Row 111 34 34 := by
  refine rowCons (realize seed1922 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1999 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1916 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1995 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2000 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base111_35 : Row 111 35 35 := by
  refine rowCons (realize seed1927 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1928 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1933 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1934 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base111_36 : Row 111 36 36 := by
  refine rowCons (realize seed1948 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2009 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base111_37 : Row 111 37 37 := by
  refine rowCons (realize seed2010 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem tri111 : Tri 111 3 := by
  refine triCons base111_3 ?_
  refine triCons base111_4 ?_
  refine triCons base111_5 ?_
  refine triCons base111_6 ?_
  refine triCons base111_7 ?_
  refine triCons base111_8 ?_
  refine triCons base111_9 ?_
  refine triCons base111_10 ?_
  refine triCons base111_11 ?_
  refine triCons base111_12 ?_
  refine triCons base111_13 ?_
  refine triCons base111_14 ?_
  refine triCons base111_15 ?_
  refine triCons base111_16 ?_
  refine triCons base111_17 ?_
  refine triCons base111_18 ?_
  refine triCons base111_19 ?_
  refine triCons base111_20 ?_
  refine triCons base111_21 ?_
  refine triCons base111_22 ?_
  refine triCons base111_23 ?_
  refine triCons base111_24 ?_
  refine triCons base111_25 ?_
  refine triCons base111_26 ?_
  refine triCons base111_27 ?_
  refine triCons base111_28 ?_
  refine triCons base111_29 ?_
  refine triCons base111_30 ?_
  refine triCons base111_31 ?_
  refine triCons base111_32 ?_
  refine triCons base111_33 ?_
  refine triCons base111_34 ?_
  refine triCons base111_35 ?_
  refine triCons base111_36 ?_
  refine triCons base111_37 ?_
  exact endTri (by decide)

theorem base112_3 : Row 112 3 3 := by
  refine rowCons (realize seed2011 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2012 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2013 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2014 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2015 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2016 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2017 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2018 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2019 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2012 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2013 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2014 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2015 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2016 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2017 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2018 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2019 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2012 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2013 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2014 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2015 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2016 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2017 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2018 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2019 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2012 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2013 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2014 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2015 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2016 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2017 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2018 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2019 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2020 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2021 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2022 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2023 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2024 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2025 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2018 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2019 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2020 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2021 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2022 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2023 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2024 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2025 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2018 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2019 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2020 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2021 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2022 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base112_4 : Row 112 4 4 := by
  refine rowCons (realize seed2026 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2027 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2028 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2029 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2030 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2031 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2032 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2033 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2026 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2027 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2028 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2029 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2030 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2031 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2032 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2033 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2026 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2027 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2028 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2029 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2030 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2031 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2032 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2033 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2026 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2027 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2028 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2029 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2030 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2031 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2032 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2033 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2034 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2035 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2036 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2029 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2037 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2031 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2038 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2033 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2034 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2035 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2039 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2029 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2040 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2031 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2038 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2033 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2034 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2035 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2041 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base112_5 : Row 112 5 5 := by
  refine rowCons (realize seed2042 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2043 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2044 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2045 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2046 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2047 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2048 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2049 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2042 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2043 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2044 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2045 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2046 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2047 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2048 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2049 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2042 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2043 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2044 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2045 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2046 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2047 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2048 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2049 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2042 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2043 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2044 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2045 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2046 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2047 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2048 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2049 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2050 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2051 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2052 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2053 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2046 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2047 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2048 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2049 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2050 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2051 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2052 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2053 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2046 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2047 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2048 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2049 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2050 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base112_6 : Row 112 6 6 := by
  refine rowCons (realize seed2054 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2055 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2056 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2057 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2058 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2059 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2060 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2061 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2054 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2055 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2056 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2057 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2058 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2059 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2060 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2061 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2054 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2055 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2056 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2057 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2058 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2059 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2060 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2061 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2054 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2055 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2056 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2057 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2058 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2062 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2060 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2063 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2064 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2065 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2066 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2057 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2067 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2068 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2060 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2063 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2064 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2065 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2066 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2057 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2067 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2068 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2060 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2063 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base112_7 : Row 112 7 7 := by
  refine rowCons (realize seed2069 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2070 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2071 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2072 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2073 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2074 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2075 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2076 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2069 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2070 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2071 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2072 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2073 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2074 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2075 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2076 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2069 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2070 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2071 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2072 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2073 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2074 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2075 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2076 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2069 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2070 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2071 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2072 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2073 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2074 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2077 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2078 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2079 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2080 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2081 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2082 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2073 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2074 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2077 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2078 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2079 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2080 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2083 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2084 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2073 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2074 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base112_8 : Row 112 8 8 := by
  refine rowCons (realize seed2085 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2086 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2087 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2088 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2089 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2090 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2091 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2092 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2085 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2086 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2087 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2088 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2089 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2090 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2091 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2092 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2085 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2086 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2087 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2088 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2089 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2090 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2091 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2092 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2085 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2086 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2087 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2088 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2093 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2090 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2091 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2092 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2094 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2095 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2096 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2097 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2093 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2098 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2099 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2100 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2094 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2095 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2096 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2101 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2093 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base112_9 : Row 112 9 9 := by
  refine rowCons (realize seed2102 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2103 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2104 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2105 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2106 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2107 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2108 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2109 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2102 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2103 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2104 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2105 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2106 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2107 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2108 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2109 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2102 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2103 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2104 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2105 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2106 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2107 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2108 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2109 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2102 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2103 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2104 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2110 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2106 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2111 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2108 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2109 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2112 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2113 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2104 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2114 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2106 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2111 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2115 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2109 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2112 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2116 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2104 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base112_10 : Row 112 10 10 := by
  refine rowCons (realize seed2117 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2118 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2119 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2120 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2121 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2122 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2123 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2124 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2117 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2118 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2119 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2120 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2121 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2122 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2123 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2124 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2117 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2118 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2119 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2120 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2121 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2122 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2123 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2124 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2117 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2118 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2125 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2120 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2121 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2122 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2123 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2124 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2126 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2118 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2125 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2127 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2121 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2122 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2128 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2129 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2126 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2118 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base112_11 : Row 112 11 11 := by
  refine rowCons (realize seed2130 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2012 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2131 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2014 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2132 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2133 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2134 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2135 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2130 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2012 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2131 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2014 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2132 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2133 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2136 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2135 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2130 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2012 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2131 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2014 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2132 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2133 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2136 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2135 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2130 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2137 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2138 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2139 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2132 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2140 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2136 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2135 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2141 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2142 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2138 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2143 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2144 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2140 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2136 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2145 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base112_12 : Row 112 12 12 := by
  refine rowCons (realize seed2146 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2027 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2028 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2147 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2030 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2148 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2032 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2149 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2146 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2027 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2028 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2147 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2030 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2148 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2032 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2149 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2146 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2027 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2028 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2147 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2030 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2148 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2032 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2149 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2146 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2150 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2036 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2151 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2037 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2148 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2152 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2149 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2146 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2150 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2039 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2151 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2040 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2153 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2154 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base112_13 : Row 112 13 13 := by
  refine rowCons (realize seed2042 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2043 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2044 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2045 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2155 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2156 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2157 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2158 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2042 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2043 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2044 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2045 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2159 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2156 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2157 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2158 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2042 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2043 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2044 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2045 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2159 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2156 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2157 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2158 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2160 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2161 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2162 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2163 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2159 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2156 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2157 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2158 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2160 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2164 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2162 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2165 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2159 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base112_14 : Row 112 14 14 := by
  refine rowCons (realize seed2054 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2055 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2056 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2166 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2058 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2059 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2167 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2061 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2054 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2055 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2056 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2166 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2058 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2059 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2167 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2061 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2054 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2055 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2056 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2166 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2058 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2062 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2168 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2169 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2064 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2170 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2171 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2166 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2172 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2173 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2168 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2169 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2064 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2170 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2174 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2175 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base112_15 : Row 112 15 15 := by
  refine rowCons (realize seed2069 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2070 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2071 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2072 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2176 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2177 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2075 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2076 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2069 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2070 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2071 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2072 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2176 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2177 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2075 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2076 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2069 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2070 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2071 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2072 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2176 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2177 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2077 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2078 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2178 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2179 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2081 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2082 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2176 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2177 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2077 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2078 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2178 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2179 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base112_16 : Row 112 16 16 := by
  refine rowCons (realize seed2085 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2086 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2087 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2088 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2089 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2090 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2091 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2092 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2085 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2086 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2087 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2088 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2089 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2090 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2091 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2092 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2085 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2086 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2087 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2088 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2093 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2090 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2091 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2092 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2180 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2181 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2182 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2097 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2093 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2098 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2099 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2100 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2180 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base112_17 : Row 112 17 17 := by
  refine rowCons (realize seed2102 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2103 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2183 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2105 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2184 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2107 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2108 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2185 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2102 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2103 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2186 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2105 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2184 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2107 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2108 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2185 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2102 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2103 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2186 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2110 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2184 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2187 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2108 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2185 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2188 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2113 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2186 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2114 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2189 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2190 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2115 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base112_18 : Row 112 18 18 := by
  refine rowCons (realize seed2117 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2191 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2119 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2120 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2192 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2193 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2123 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2124 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2117 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2194 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2119 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2120 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2192 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2193 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2123 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2124 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2117 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2194 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2195 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2120 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2192 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2193 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2123 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2124 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2196 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2194 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2195 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2197 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2198 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2193 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base112_19 : Row 112 19 19 := by
  refine rowCons (realize seed2130 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2012 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2131 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2014 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2132 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2133 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2136 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2135 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2130 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2012 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2131 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2014 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2132 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2133 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2136 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2135 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2130 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2137 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2138 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2139 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2132 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2199 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2136 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2135 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2200 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2142 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2138 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2143 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base112_20 : Row 112 20 20 := by
  refine rowCons (realize seed2201 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2027 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2028 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2147 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2030 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2148 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2032 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2149 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2201 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2027 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2028 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2147 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2030 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2148 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2032 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2149 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2201 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2150 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2036 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2202 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2037 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2148 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2152 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2149 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2201 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2150 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2039 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base112_21 : Row 112 21 21 := by
  refine rowCons (realize seed2042 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2043 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2044 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2045 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2159 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2156 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2157 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2203 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2042 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2043 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2044 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2045 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2159 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2156 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2157 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2203 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2160 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2161 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2204 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2163 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2159 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2156 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2157 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2205 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2160 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base112_22 : Row 112 22 22 := by
  refine rowCons (realize seed2054 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2055 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2056 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2166 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2058 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2059 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2167 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2061 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2054 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2055 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2056 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2166 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2058 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2062 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2168 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2169 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2064 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2170 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2171 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2166 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2172 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2173 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2168 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2169 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base112_23 : Row 112 23 23 := by
  refine rowCons (realize seed2069 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2070 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2071 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2072 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2176 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2177 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2075 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2076 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2069 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2070 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2071 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2072 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2176 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2177 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2077 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2078 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2178 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2179 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2081 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2082 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2176 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2177 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base112_24 : Row 112 24 24 := by
  refine rowCons (realize seed2085 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2086 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2087 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2088 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2089 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2090 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2091 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2092 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2085 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2086 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2087 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2088 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2093 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2090 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2091 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2092 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2180 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2181 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2182 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2097 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2093 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base112_25 : Row 112 25 25 := by
  refine rowCons (realize seed2102 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2103 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2186 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2105 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2184 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2107 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2108 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2185 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2102 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2103 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2186 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2110 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2184 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2187 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2108 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2185 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2188 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2113 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2186 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base112_26 : Row 112 26 26 := by
  refine rowCons (realize seed2117 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2194 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2119 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2120 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2192 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2193 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2123 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2124 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2117 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2194 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2195 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2120 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2192 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2193 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2123 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2124 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2196 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2194 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base112_27 : Row 112 27 27 := by
  refine rowCons (realize seed2130 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2012 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2131 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2014 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2132 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2133 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2136 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2135 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2130 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2137 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2138 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2139 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2132 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2199 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2136 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2135 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base112_28 : Row 112 28 28 := by
  refine rowCons (realize seed2201 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2027 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2028 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2147 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2030 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2148 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2032 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2149 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2201 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2150 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2036 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2202 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2037 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2148 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2152 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base112_29 : Row 112 29 29 := by
  refine rowCons (realize seed2042 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2043 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2044 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2045 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2159 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2156 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2157 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2203 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2160 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2161 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2204 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2163 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2159 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base112_30 : Row 112 30 30 := by
  refine rowCons (realize seed2054 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2055 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2056 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2166 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2058 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2062 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2168 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2169 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2064 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2170 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2171 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2166 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base112_31 : Row 112 31 31 := by
  refine rowCons (realize seed2069 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2070 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2071 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2072 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2176 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2177 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2077 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2078 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2178 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2179 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base112_32 : Row 112 32 32 := by
  refine rowCons (realize seed2085 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2086 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2087 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2088 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2093 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2090 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2091 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2092 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2180 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base112_33 : Row 112 33 33 := by
  refine rowCons (realize seed2102 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2103 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2186 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2110 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2184 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2187 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2108 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base112_34 : Row 112 34 34 := by
  refine rowCons (realize seed2117 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2194 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2195 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2120 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2192 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2193 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base112_35 : Row 112 35 35 := by
  refine rowCons (realize seed2130 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2137 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2138 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2139 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base112_36 : Row 112 36 36 := by
  refine rowCons (realize seed2201 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2206 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2207 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base112_37 : Row 112 37 37 := by
  refine rowCons (realize seed2160 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem tri112 : Tri 112 3 := by
  refine triCons base112_3 ?_
  refine triCons base112_4 ?_
  refine triCons base112_5 ?_
  refine triCons base112_6 ?_
  refine triCons base112_7 ?_
  refine triCons base112_8 ?_
  refine triCons base112_9 ?_
  refine triCons base112_10 ?_
  refine triCons base112_11 ?_
  refine triCons base112_12 ?_
  refine triCons base112_13 ?_
  refine triCons base112_14 ?_
  refine triCons base112_15 ?_
  refine triCons base112_16 ?_
  refine triCons base112_17 ?_
  refine triCons base112_18 ?_
  refine triCons base112_19 ?_
  refine triCons base112_20 ?_
  refine triCons base112_21 ?_
  refine triCons base112_22 ?_
  refine triCons base112_23 ?_
  refine triCons base112_24 ?_
  refine triCons base112_25 ?_
  refine triCons base112_26 ?_
  refine triCons base112_27 ?_
  refine triCons base112_28 ?_
  refine triCons base112_29 ?_
  refine triCons base112_30 ?_
  refine triCons base112_31 ?_
  refine triCons base112_32 ?_
  refine triCons base112_33 ?_
  refine triCons base112_34 ?_
  refine triCons base112_35 ?_
  refine triCons base112_36 ?_
  refine triCons base112_37 ?_
  exact endTri (by decide)

end Ober
