# Permissions: my bookmarks, shared with my team

All permissions stand on the tables. The procedures say what happens, and none of them says who may do it.

## The tables

```lang
enum TeamRole { reader, editor }

role reader(t: Team.id) from TeamMember where { team: t, role: TeamRole.reader } take user
role editor(t: Team.id) from TeamMember where { team: t, role: TeamRole.editor } take user

table Team
  owner: User
  name: text(1 to 100)

  can
    read: owner, reader(id), editor(id)
    attach: owner, editor(id)
    add: owner
    edit(name): owner
    remove: owner

table TeamMember
  team: partOf Team
  user: User
  role: TeamRole
  unique(team, user)

  can
    read: user, team.owner
    add: team.owner
    edit(role): team.owner
    remove: user, team.owner

table Bookmark
  owner: User
  team: optional Team
  url: text(1 to 2048)
  title: text(1 to 512)

  can
    read: owner, team.owner, reader(team), editor(team)
    add: owner
    edit(url, title): owner, editor(team)
    edit(team): owner
    remove: owner
```

Two things stand behind a right here. `owner` is a field of the row. `editor(team)` is a lookup: this bookmark's team goes in, and its editors come out. A bookmark without a team is its owner's alone.

If these are the rows of TeamMember, then `editor` of Design is Ana, and `reader` is Ben. Cleo is in neither, because that row belongs to Sales.

| team | user | role |
| --- | --- | --- |
| Design | Ana | editor |
| Design | Ben | reader |
| Sales | Cleo | reader |

`edit` names its fields. An editor may change the title and the address. Only the owner may change `team`, or an editor could move my bookmark to a team of their own.

## The procedures

```lang
procedure listBookmarks()
  fails: "Failed to list your bookmarks."

  return list Bookmark newest limit 100 pick { id, title, url, team }

procedure updateBookmark(id: Bookmark.id, newTitle: Bookmark.title)
  fails: "Failed to save the bookmark."
  only: edits Bookmark where { id }

  const found = read Bookmark where { id } pick { id, title, url }
  if (found == Nothing) return NotFound

  const updated = found with { title: newTitle }
  save updated
  return updated pick { id, title, url }

procedure shareWithTeam(id: Bookmark.id, team: Team.id)
  fails: "Failed to share the bookmark."
  only: edits Bookmark where { id }

  const found = read Bookmark where { id } pick { id }
  if (found == Nothing) return NotFound

  save found with { team: team }
  return Done

procedure deleteBookmark(id: Bookmark.id)
  fails: "Failed to delete the bookmark."
  only: removes Bookmark where { id }

  const found = read Bookmark where { id } pick { id }
  if (found == Nothing) return NotFound

  remove found
  return Done
```

### Teams and roles

```lang
procedure deleteTeam(id: Team.id)
  fails: "Failed to delete the team."
  only: removes Team where { id }

  const found = read Team where { id } pick { id }
  if (found == Nothing) return NotFound

  remove found
  return Done

procedure setRole(team: Team.id, user: User.id, role: TeamRole)
  fails: "Failed to change the role."
  only:
    adds TeamMember where { team, user }
    edits TeamMember where { team, user }

  const found = read TeamMember where { team, user } pick { id }
  if (found == Nothing)
    save new TeamMember { team, user, role }
    return Done

  save found with { role: role }
  return Done
```

`updateBookmark` and the others name behind `pick` what they ask for. Where only the row itself matters, that is its `id`.

`save updated` needs the right `edit(title)`, because the title is what changed, and the table knows who has it. A reader who tries is refused. Someone who may not even read it gets `NotFound`, so nobody learns that a bookmark exists. Someone who isn't signed in gets `SignedOut`.

`shareWithTeam` needs two rights: to change the bookmark's `team`, and to `attach` something to that team. A reader of the team can't bring in bookmarks, and neither can a stranger who knows its id. The answer is the same for a team that doesn't exist.

## What it adds up to

The compiler can print both of these from the program, so they are never out of date.

| | Owner | Editor | Reader | Anyone else |
| --- | --- | --- | --- | --- |
| Read | yes | yes | yes | not found |
| Change title and address | yes | yes | no | not found |
| Share with a team | yes, if they are that team's owner or editor | no | no | not found |
| Delete | yes | no | no | not found |

The team's owner may read what is shared with the team. Only the team's owner and editors can bring in bookmarks, and only their own.

| Route | Who can use it | Rights it asks for |
| --- | --- | --- |
| `listBookmarks` | signedIn | read |
| `updateBookmark` | signedIn | read, edit(title) |
| `shareWithTeam` | signedIn | read, edit(team), and attach on the team |
| `deleteBookmark` | signedIn | read, remove |
| `deleteTeam` | signedIn | read and remove on the team |
| `setRole` | signedIn | read on TeamMember. For a new member add, and attach on the team. For one who is there edit(role) |

## What gets proven once

- No procedure changes a field without the right for it. The one exception is a deleted team: its bookmarks stay and lose their `team`, because that field is optional.
- Only a team's owner adds members and changes roles. Members can leave by themselves.
- Whoever leaves a team loses from the next request on what they could read as a member. Their own bookmarks stay theirs, a team's owner stays its owner, and what a screen has already loaded isn't taken back.

These are about the tables, so they hold for every procedure that will ever be written over them.

## Still open

- May an editor delete? Here only the owner may.
- What happens to a bookmark in a team when its owner leaves the team? It stays the owner's here, and the team keeps seeing it.
