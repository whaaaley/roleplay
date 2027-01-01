# A to-do app, as a draft

What the first app in roleplay could look like. It is a draft, so nothing of it is decided. Teams and their roles come from [domain.md](domain.md).

There are three layers: a team has lists, and a list has to-dos. A list without a team is its owner's alone.

```lang
// todos

from teams take { Team, reader, editor }

table TodoList
  owner: User
  team: optional Team
  name: text(1 to 100)

  can
    read: owner, reader(team), editor(team)
    attach: owner, editor(team)
    add: owner
    edit(name): owner, editor(team)
    edit(team): owner
    remove: owner

table Todo
  inside: partOf TodoList
  title: text(1 to 200)
  finished: boolean

  can
    read: inside.owner, reader(inside.team), editor(inside.team)
    add: inside.owner, editor(inside.team)
    edit(title, finished): inside.owner, editor(inside.team)
    remove: inside.owner, editor(inside.team)

procedure listTodos(inside: TodoList.id)
  fails: "Failed to list the to-dos."

  return list Todo where { inside } newest limit 100 pick { id, title, finished }

procedure addTodo(inside: TodoList.id, title: Todo.title)
  fails: "Failed to add the to-do."
  only: adds Todo where { inside }

  const made = new Todo { inside, title, finished: false }
  save made
  return made pick { id, title, finished }

procedure finishTodo(id: Todo.id, finished: boolean)
  fails: "Failed to save the to-do."
  only: edits Todo where { id }

  const found = read Todo where { id } pick { id }
  if (found == Nothing) return NotFound

  save found with { finished: finished }
  return Done

procedure deleteTodo(id: Todo.id)
  fails: "Failed to delete the to-do."
  only: removes Todo where { id }

  const found = read Todo where { id } pick { id }
  if (found == Nothing) return NotFound

  remove found
  return Done

test "Nobody outside a list sees its to-dos"
  given asker: User, chores: TodoList

  const answer = asker asks listTodos(chores.id)

  if (asker.id != chores.owner && !(asker.id in reader(chores.team) || asker.id in editor(chores.team)))
    expect answer == { rows: [], next: Nothing }

test "Only the owner and the editors of a list add to it"
  given asker: User, chores: TodoList, title: Todo.title

  const before = list Todo
  const answer = asker asks addTodo(chores.id, title)

  if (asker.id == chores.owner || asker.id in editor(chores.team))
    expect answer == Worked
    expect every (old of before, old.id != answer.id)
    const made = read Todo where { id: answer.id }
    expect made != Nothing
    expect made pick { inside, title, finished } == { inside: chores.id, title: title, finished: false }
  if (asker.id != chores.owner && !(asker.id in editor(chores.team)))
    expect answer != Worked
    expect list Todo == before

test "Only the owner and the editors of a list delete its to-dos"
  given asker: User, item: Todo

  const inside = read TodoList where { id: item.inside }
  expect inside != Nothing
  const answer = asker asks deleteTodo(item.id)

  if (asker.id == inside.owner || asker.id in editor(inside.team))
    expect answer == Done
    expect read Todo where { id: item.id } == Nothing
  if (asker.id != inside.owner && !(asker.id in editor(inside.team)))
    expect answer != Done
    expect read Todo where { id: item.id } == item

test "Nobody outside a list changes its to-dos"
  given asker: User, item: Todo, finished: boolean
  const inside = read TodoList where { id: item.inside }
  expect inside != Nothing
  const answer = asker asks finishTodo(item.id, finished)

  if (asker.id == inside.owner || asker.id in editor(inside.team))
    expect answer == Done
    expect read Todo where { id: item.id } == item with { finished: finished }
  if (asker.id != inside.owner && !(asker.id in editor(inside.team)))
    expect answer != Done
    expect read Todo where { id: item.id } == item
```

Two things keep it from compiling by today's rules. The first is that it has only tests about every case. [What is needed](tests.md#what-is-needed) asks for tests with rows as well, so that a person sees who gets what, and those are left out here.

The second is `editor(inside.team)`. A role takes a field of its own row, as in `editor(team)`, and here the team stands one row further up. A user is found through one dot already, as in `team.owner`, so the suggestion is to allow the same dot in a role.
